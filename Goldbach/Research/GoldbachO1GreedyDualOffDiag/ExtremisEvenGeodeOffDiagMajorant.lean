import Goldbach.Research.AlphaZeroBounds.GoldbachAlphaZeroOneSidedBridge
import Goldbach.Research.PairedContinuation.GoldbachExtremisWeightedGramCSAndSignedOMCBridge
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
import Goldbach.Research.PronicPairBudget.PronicRungBracket
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.ZeroSieveAsymptoticO1Closure
import LimitsAndBounds.PrimeGaps.PromotedConditionalResidualAndAllDegreeBonferroniBridge
import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
import Topologies.CoordinateGridTopology
import LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
import Goldbach.Research.PairedContinuation.BilateralM3CompulsoryOverlapDisjointSemiprimeAndBonferroniBridge
import ExactSpecies.RSC_canonicalDefinitions
import Goldbach.Research.PairedContinuation.GoldbachAlphaZeroCS

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.GoldbachO1GreedyDualOffDiag

section

open Finset V331 GoldbachPronicPairBudget
open Goldbach.Research.PairedContinuation
open GoldbachExtremisWeightedGramCSAndSignedOMCBridge
open GoldbachExtremisSliverZone2AndClampedOverlapBridge
open ExactSpecies.RSC_canonicalDefinitions (IsPurePk)
open BilateralM3CompulsoryOverlapDisjointSemiprimeAndBonferroniBridge
open LimitsAndBounds.PrimeGaps.PromotedConditionalResidualAndAllDegreeBonferroniBridge
open Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard Topologies.CoordinateGridTopology
open LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence

variable {E q x : ℕ} {A B H : Finset ℕ}

def rightProduct (E q x : ℕ) := x * ((E-x)/q)
def strikes (B : Finset ℕ) (n : ℕ) := B.filter (· ∣ n)
def headBank (E : ℕ) (B : Finset ℕ) := ∀ p ∈ B, Nat.Prime p ∧ p ≤ icbrtNat E
def candidates (E q : ℕ) (A : Finset ℕ) :=
  (Ico 7 (extremisP0 E ^ 2)).filter fun x =>
    2 ≤ E-x ∧ q ∣ E-x ∧ strikes A (rightProduct E q x) = ∅

def geode (E q : ℕ) (B : Finset ℕ) (m x : ℕ) :=
  bonfPoly (2*m) (strikes B (rightProduct E q x)).card

theorem right_shear {W p : ℕ} (hw : 1 ≤ W) (hq : 0 < q) (hp : 0 < p)
    (hx : x ∈ candidates E q A) :
    ∃ (c : GridCoord W) (w : WaveShearQuotientWitness),
      ofGridCoord c = E-x ∧ w.A = W ∧ w.d = q ∧ w.cardinal = E-x ∧
      w.rem = 0 ∧ rightProduct E q x = x*w.u_cof ∧
      (p*q)*(w.u_cof/p) + q*(w.u_cof%p) = E-x ∧ q*(w.u_cof%p) < p*q := by
  obtain ⟨w,h₁,h₂,h₃,h₄⟩ := mkWaveShearQuotientWitness W hw q hq (E-x)
  change (w.u_cof,w.rem) = ((E-x)/q,(E-x)%q) at h₄
  obtain ⟨hu,hr⟩ := Prod.mk.inj h₄
  have h0 := Nat.mod_eq_zero_of_dvd (mem_filter.mp hx).2.2.1
  refine ⟨toGridCoord W hw _, w, ofGridCoord_toGridCoord hw _,h₁,h₂,h₃,hr.trans h0,?_⟩
  rw [hu]
  exact ⟨rfl,by simpa only [h0,zero_add] using
    lifted_quotient_remainder_identity (E-x) q p hq hp⟩

theorem clear_on_hits (hb : headBank E B) (hx : x ∈ armRightHits (extremisCarrierV E) E q) :
    strikes B (rightProduct E q x) = ∅ := by
  obtain ⟨hs,hd⟩ := mem_filter.mp hx
  obtain ⟨_,_,hl,hr⟩ := mem_filter.mp hs
  apply eq_empty_of_forall_notMem
  intro p h
  obtain ⟨hB,hp⟩ := mem_filter.mp h
  obtain ⟨pr,le⟩ := hb p hB
  rcases pr.dvd_mul.mp hp with h|h
  · exact (bilatHeadRough_iff _ _).mp hl p pr le h
  · exact (bilatHeadRough_iff _ _).mp hr p pr le (h.trans (Nat.div_dvd_of_dvd hd))

theorem hits_subset (ha : headBank E A) :
    armRightHits (extremisCarrierV E) E q ⊆ candidates E q A := by
  intro x hx
  obtain ⟨hs,hd⟩ := mem_filter.mp hx
  obtain ⟨hi,hy,_⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨hi,hy,hd,clear_on_hits ha hx⟩

theorem geode_dominates
    (free : ∀ x ∈ armRightHits (extremisCarrierV E) E q, strikes B (rightProduct E q x) = ∅)
    (m : ℕ) (x : ℕ) :
    (if x ∈ armRightHits (extremisCarrierV E) E q then 1 else 0) ≤ geode E q B m x := by
  unfold geode
  split
  · rename_i hx
    rw [free x hx,card_empty]
    simpa using (bonfPoly_even_nonneg_and_ge_ind m 0).2
  · exact (bonfPoly_even_nonneg_and_ge_ind _ _).1

theorem armRightCount_le_even_geode_of_clear (ha : headBank E A)
    (free : ∀ x ∈ armRightHits (extremisCarrierV E) E q, strikes B (rightProduct E q x) = ∅)
    (m : ℕ) :
    (armRightCount (extremisCarrierV E) E q : ℤ) ≤ ∑ x ∈ candidates E q A, geode E q B m x := by
  have h := sum_le_sum (s := candidates E q A) (fun x _ => geode_dominates free m x)
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hits_subset ha)] at h
  simpa [armRightCount] using h

theorem armRightCount_le_even_geode (ha : headBank E A) (hb : headBank E B) (m : ℕ) :
    (armRightCount (extremisCarrierV E) E q : ℤ) ≤ ∑ x ∈ candidates E q A, geode E q B m x :=
  armRightCount_le_even_geode_of_clear ha (fun _ hx => clear_on_hits hb hx) m

theorem ordered_pairs_no_reuse (E : ℕ) :
    let hits := fun q => (armRightHits (extremisCarrierV E) E q).offDiag
    let Q := extremisLateUnshieldedBank E
    (Q.biUnion hits).card = ∑ q ∈ Q, (hits q).card := by
  intro hits Q
  apply card_biUnion
  intro a ha b hb hne
  apply disjoint_left.mpr
  intro z hz hw
  obtain ⟨xa,ya,ne⟩ := mem_offDiag.mp hz
  obtain ⟨xb,yb,_⟩ := mem_offDiag.mp hw
  apply hne
  rcases lt_or_gt_of_ne ne with h|h
  · exact card_le_one.mp (no_double_coincidence (E := E) h) a (mem_filter.mpr ⟨ha,xa,ya⟩)
      b (mem_filter.mpr ⟨hb,xb,yb⟩)
  · exact card_le_one.mp (no_double_coincidence (E := E) h) a (mem_filter.mpr ⟨ha,ya,xa⟩)
      b (mem_filter.mpr ⟨hb,yb,xb⟩)

theorem offDiag_card_le_geode_offdiag (hs : H ⊆ A) (b : ℕ → ℤ)
    (hb : ∀ x ∈ A, (if x ∈ H then 1 else 0) ≤ b x) :
    (∀ x ∈ A, 0 ≤ b x) ∧ (H.offDiag.card : ℤ) ≤
      (∑ x ∈ A, b x)^2 - ∑ x ∈ A, (b x)^2 := by
  have pos : ∀ x ∈ A, 0 ≤ b x := fun x hx => le_trans (by split <;> norm_num) (hb x hx)
  have one : ∀ x ∈ H, 1 ≤ b x := fun x hx => by simpa [hx] using hb x (hs hx)
  let f := fun z : ℕ × ℕ => b z.1 * b z.2
  have eq : (∑ x ∈ A, b x)^2 = (∑ x ∈ A, (b x)^2) + ∑ z ∈ A.offDiag, f z := by
    have diagEq : ∑ z ∈ A.diag, f z = ∑ x ∈ A, (b x)^2 := by rw [sum_diag]; simp [f,sq]
    rw [← diagEq, ← sum_union A.disjoint_diag_offDiag,
      diag_union_offDiag, sum_product]
    simp only [f,sq,sum_mul,mul_sum]
    exact sum_comm
  refine ⟨pos,?_⟩
  rw [eq,add_sub_cancel_left]
  calc
    _ = ∑ _z ∈ H.offDiag, (1:ℤ) := by simp
    _ ≤ ∑ z ∈ H.offDiag, f z := sum_le_sum fun z hz =>
      one_le_mul_of_one_le_of_one_le (one _ (mem_offDiag.mp hz).1) (one _ (mem_offDiag.mp hz).2.1)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (offDiag_mono hs) fun _ hz _ =>
      mul_nonneg (pos _ (mem_offDiag.mp hz).1) (pos _ (mem_offDiag.mp hz).2.1)

theorem peel_source {n a b : ℕ} {T : Finset ℕ} (hn : n+1 ≤ T.card)
    (ht : ∀ p ∈ T, Nat.Prime p ∧ a < p) (gap : ∀ p, Nat.Prime p → a < p → b ≤ p) :
    ∃ S : Finset ℕ, n ≤ S.card ∧ (∀ p ∈ S, Nat.Prime p ∧ b < p) ∧
      b * (∏ p ∈ S, p) ≤ ∏ p ∈ T, p := by
  have ne := card_pos.mp (show 0 < T.card by linarith)
  let t := T.min' ne
  have h : t ∈ T := T.min'_mem ne
  have lb := gap _ (ht t h).1 (ht t h).2
  refine ⟨T.erase t, by rw [card_erase_of_mem h]; exact Nat.le_sub_one_of_lt hn,?_,?_⟩
  · intro p hp
    obtain ⟨hnp,hm⟩ := mem_erase.mp hp
    exact ⟨(ht p hm).1,lb.trans_lt (lt_of_le_of_ne (T.min'_le _ hm) (Ne.symm hnp))⟩
  · exact (Nat.mul_le_mul_right _ lb).trans (le_of_eq (T.mul_prod_erase (fun p => p) h))

theorem five_source_floor {T : Finset ℕ} (ht : ∀ p ∈ T, Nat.Prime p ∧ 11 < p)
    (h : 5 ≤ T.card) : 13*17*19*23*29 ≤ ∏ p ∈ T, p := by
  obtain ⟨a,na,pa,ea⟩ := peel_source (b := 13) h ht (by
    intro p hp h₁; by_contra! h₂; interval_cases p; norm_num at hp)
  obtain ⟨b,nb,pb,eb⟩ := peel_source (b := 17) na pa (by
    intro p hp h₁; by_contra! h₂; interval_cases p <;> norm_num at hp)
  obtain ⟨c,nc,pc,ec⟩ := peel_source (b := 19) nb pb (by
    intro p hp h₁; by_contra! h₂; interval_cases p; norm_num at hp)
  obtain ⟨d,nd,pd,ed⟩ := peel_source (b := 23) nc pc (by
    intro p hp h₁; by_contra! h₂; interval_cases p <;> norm_num at hp)
  obtain ⟨e,_,pe,ee⟩ := peel_source (b := 29) nd pd (by
    intro p hp h₁; by_contra! h₂; interval_cases p <;> norm_num at hp)
  have he : 0 < ∏ p ∈ e, p := prod_pos fun p hp => (pe p hp).1.pos
  linarith

theorem four_strikes (hb : ∀ p ∈ B, Nat.Prime p ∧ 11 < p)
    {n : ℕ} (hn : 0 < n) (lt : n < 13*17*19*23*29) : (strikes B n).card ≤ 4 := by
  have ht : ∀ p ∈ strikes B n, Nat.Prime p ∧ 11 < p := fun p hp => hb p (mem_filter.mp hp).1
  have hd := prod_primes_dvd (s := strikes B n) n
    (fun p hp => (ht p hp).1.prime) (fun _ hp => (mem_filter.mp hp).2)
  by_contra! h
  exact (not_lt_of_ge ((five_source_floor ht h).trans (Nat.le_of_dvd hn hd))) lt

theorem extremis_w5_depth_le_8 (hb : ∀ p ∈ B, Nat.Prime p ∧ 11 < p)
    (h₁ : extremisP0 E ^ 2 < 13*17*19*23*29) (h₂ : E-x < 13*17*19*23*29*q)
    (hx : x ∈ candidates E q A) :
    (strikes B x).card ≤ 4 ∧ (strikes B ((E-x)/q)).card ≤ 4 ∧
    (strikes B (rightProduct E q x)).card ≤ 8 ∧
    geode E q B 4 x = if strikes B (rightProduct E q x) = ∅ then 1 else 0 := by
  obtain ⟨hi,hy,hq,_⟩ := mem_filter.mp hx
  have hp : 0 < q := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at h₂; exact (Nat.not_lt_zero _ h₂))
  have hu : 0 < E-x := lt_of_lt_of_le (by norm_num) hy
  have a := four_strikes hb (show 0 < x from lt_of_lt_of_le (by norm_num) (mem_Ico.mp hi).1)
    ((mem_Ico.mp hi).2.trans h₁)
  have b := four_strikes hb (Nat.div_pos (Nat.le_of_dvd hu hq) hp) ((Nat.div_lt_iff_lt_mul hp).mpr h₂)
  have sub : strikes B (rightProduct E q x) ⊆ strikes B x ∪ strikes B ((E-x)/q) := by
    intro p h
    obtain ⟨hm,hd⟩ := mem_filter.mp h
    rcases (hb p hm).1.dvd_mul.mp hd with hl|hr
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,hl⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hm,hr⟩)
  have h8 : (strikes B (rightProduct E q x)).card ≤ 8 :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add a b))
  exact ⟨a,b,h8,by
    unfold geode
    rw [show 2*4 = 8 from rfl,bonfPoly_eq_zero_ind_of_le h8]
    simp only [card_eq_zero]⟩

theorem late_cofactor_birth_bound (hq : q ∈ extremisLateUnshieldedBank E)
    (h₁ : extremisP0 E ^ 2 < 13*17*19*23*29) (x : ℕ) :
    E-x < 13*17*19*23*29*q := by
  have h := (Nat.sub_le E x).trans_lt (extremisP0_cube_gt E)
  rw [pow_succ] at h
  exact h.trans_le (Nat.mul_le_mul h₁.le (late_prime_bounds hq).2.2.1)

theorem depth_eight_full_bank (hq : q ∈ extremisLateUnshieldedBank E)
    (hb : headBank E B) (hlo : ∀ p ∈ B, 11 < p)
    (cover : ∀ p, Nat.Prime p → p ≤ icbrtNat E → p ∈ A ∨ p ∈ B)
    (h₁ : extremisP0 E ^ 2 < 13*17*19*23*29)
    (hx : x ∈ candidates E q A) :
    geode E q B 4 x = if x ∈ armRightHits (extremisCarrierV E) E q then 1 else 0 := by
  rw [(extremis_w5_depth_le_8 (fun p hp => ⟨(hb p hp).1,hlo p hp⟩) h₁ (late_cofactor_birth_bound hq h₁ x) hx).2.2.2]
  obtain ⟨hi,hy,hd,hc⟩ := mem_filter.mp hx
  obtain ⟨pr,gt,_⟩ := late_prime_bounds hq
  have back : strikes B (rightProduct E q x) = ∅ → x ∈ armRightHits (extremisCarrierV E) E q := by
    intro hz
    have free (p : ℕ) (hp : Nat.Prime p) (hle : p ≤ icbrtNat E) : ¬ p ∣ rightProduct E q x := by
      intro h
      rcases cover p hp hle with ha|hm
      · exact (notMem_empty p) (hc ▸ (show p ∈ strikes A (rightProduct E q x) from mem_filter.mpr ⟨ha,h⟩))
      · exact (notMem_empty p) (hz ▸ (show p ∈ strikes B (rightProduct E q x) from mem_filter.mpr ⟨hm,h⟩))
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hi,hy,(bilatHeadRough_iff _ _).mpr
      (fun p hp le dv => free p hp le (dvd_mul_of_dvd_left dv _)), (bilatHeadRough_iff _ _).mpr ?_⟩,hd⟩
    intro p hp le dv
    have hdv : p ∣ q*((E-x)/q) := by rwa [Nat.mul_div_cancel' hd]
    rcases hp.dvd_mul.mp hdv with pd|pu
    · exact (ne_of_lt (le.trans_lt gt)) ((Nat.prime_dvd_prime_iff_eq hp pr).mp pd)
    · exact free p hp le (dvd_mul_of_dvd_right pu _)
  by_cases h : x ∈ armRightHits (extremisCarrierV E) E q
  · simp [h,clear_on_hits hb h]
  · simp [h,mt back h]

def geodePrice (E : ℕ) (u : ℕ → ℤ) : ℚ :=
  (∑ q ∈ extremisLateUnshieldedBank E, (q:ℚ)*u q) / ((extremisCarrierV E).card:ℚ)^2

theorem extremis_even_geode_linear_and_offdiag_pair_majorant
    (ha : headBank E A) (hb : headBank E B) (m : ℕ) :
    let S := extremisCarrierV E
    let Q := extremisLateUnshieldedBank E
    let u := fun q => ∑ x ∈ candidates E q A, geode E q B m x
    let v := fun q => (u q)^2 - ∑ x ∈ candidates E q A, (geode E q B m x)^2
    let L := min (geodePrice E u)
      ((E.sqrt:ℚ) * (S.card + ((extremisTopBand E).card.choose 2:ℚ)) / (S.card:ℚ)^2)
    linearZero S E Q ≤ L ∧ pairZero S E Q ≤ geodePrice E v ∧
    (∀ q ∈ Q, ∀ x ∈ candidates E q A, (∀ p ∈ B, 11 < p) →
      extremisP0 E ^ 2 < 13*17*19*23*29 →
      (strikes B (rightProduct E q x)).card ≤ 8 ∧
      geode E q B 4 x = if strikes B (rightProduct E q x) = ∅ then 1 else 0) ∧
    (50 ≤ E → E%2 = 0 → 2 < S.card →
      pronicHarmonicUpper Q * (L + geodePrice E v) < (1-(2:ℚ)/S.card)^2 →
      ∃ p q : ℕ, IsPurePk 1 p ∧ IsPurePk 1 q ∧ p < q ∧ p+q = E) := by
  intro S Q u v L
  have hl : linearZero S E Q ≤ L := by
    refine le_min (div_le_div_of_nonneg_right (sum_le_sum fun q _ =>
      mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg q)) (sq_nonneg _))
      (extremis_linearZero_le_sqrt_div_s E)
    exact_mod_cast armRightCount_le_even_geode (q := q) ha hb m
  have hv : pairZero S E Q ≤ geodePrice E v := by
    refine div_le_div_of_nonneg_right (sum_le_sum fun q _ =>
      mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg q)) (sq_nonneg _)
    have aux : ((armRightHits S E q).offDiag.card:ℤ) ≤ v q :=
      (offDiag_card_le_geode_offdiag (hits_subset ha) (geode E q B m)
        (fun x _ => geode_dominates (fun _ hx => clear_on_hits hb hx) m x)).2
    exact_mod_cast aux
  exact ⟨hl,hv,fun _ hq x hx lo h₁ => (extremis_w5_depth_le_8
    (fun p hp => ⟨(hb p hp).1,lo p hp⟩) h₁ (late_cofactor_birth_bound hq h₁ x) hx).2.2,
    fun he hev hs => goldbach_alpha0_of_one_sided_caps he hev hs hl hv⟩

end
end ExactFlickerTheorem.Research.GoldbachO1GreedyDualOffDiag
