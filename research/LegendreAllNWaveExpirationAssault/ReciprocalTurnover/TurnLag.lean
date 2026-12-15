import TurnDepth
import TurnReturn
import TurnHeadOnly
import TurnResidual
import TurnFloor

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N W b h x y : ℕ} {S : Finset ℕ}

theorem lag_rank (hs : S ⊆ gapPrimes b N.sqrt) (hb : N < (b+1)^3)
    (hh : h ∈ Ioc 0 N) :
    let T := struckLabels S h
    let d := ∏ q ∈ T, q
    T.card ≤ 2 ∧ (T.card = 2 → icbrtNat (N*N+2*N) < d ∧
      ∃ k ∈ Icc 1 b, h = d*k) := by
  intro T d
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hh
  have ht : T ⊆ h.primeFactors := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp (hs hp)).2,hd,hl.ne'⟩
  have hd : d ∣ h :=
    (prod_dvd_prod_of_subset _ _ (fun i => i) ht).trans (Nat.prod_primeFactors_dvd _)
  have h0 : (b+1)^T.card ≤ d := by
    simpa only [prod_const] using (prod_le_prod (s := T) (f := fun _ => b+1)
      (g := fun i => i) fun i hi =>
        (mem_Ioc.mp (mem_filter.mp (hs (mem_filter.mp hi).1)).1).1)
  have h3 := (Nat.le_of_dvd hl hd).trans_lt (hu.trans_lt hb)
  constructor
  · exact le_of_not_gt fun he =>
      h3.not_ge ((Nat.pow_le_pow_right (Nat.succ_pos b) (show 3 ≤ T.card from he)).trans h0)
  intro he
  rw [he] at h0
  refine ⟨(cube_separation hb).trans_le h0,?_⟩
  obtain ⟨k,hk⟩ := hd
  refine ⟨k,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left (hk ▸ hl : 0 < d*k),?_⟩,hk⟩
  apply le_of_not_gt
  intro hgt
  exact hb.not_ge (by rw [pow_succ]; exact (Nat.mul_le_mul h0 hgt).trans (hk ▸ hu))

theorem lag_labels (hc : x.Coprime 2) (he : y = x + 2*h) :
    struckLabels S x ∩ struckLabels S y = struckLabels S x ∩ struckLabels S h := by
  ext q
  rw [mem_inter,mem_inter]
  apply and_congr_right
  intro hx
  obtain ⟨hq,hd⟩ := mem_filter.mp hx
  simp only [struckLabels,mem_filter,hq,true_and,he,Nat.dvd_add_right hd]
  exact ⟨(hc.of_dvd_left hd).dvd_of_dvd_mul_left,fun hq' => dvd_mul_of_dvd_right hq' _⟩

theorem lag_witness (hw : 2 ∣ W) (hx : x ∈ unitShell W N) (hy : y ∈ unitShell W N)
    (hlt : x < y) : ∃ h ∈ Ioc 0 N, y = x + 2*h := by
  obtain ⟨hx,hcx⟩ := mem_filter.mp hx
  obtain ⟨hy,hcy⟩ := mem_filter.mp hy
  obtain ⟨a,ha⟩ := Nat.coprime_two_right.mp (hcx.of_dvd_right hw)
  obtain ⟨c,hd⟩ := Nat.coprime_two_right.mp (hcy.of_dvd_right hw)
  have h := Nat.sub_add_cancel (show a ≤ c by linarith)
  refine ⟨c-a,mem_Ioc.mpr ⟨?_,?_⟩,?_⟩
  · linarith
  · linarith [(mem_Ioc.mp hx).1,(mem_Ioc.mp hy).2]
  · linarith

theorem shared_lower_read (hx : x ∈ pulse1Survivors W N b)
    (hs : S ⊆ gapPrimes b N.sqrt) (hb : N < (b+1)^3) (h1 : 1 ≤ b)
    (hc : b ≤ N.sqrt) (hm : 1 < (struckLabels S x).card) :
    lowerSign N x = lateValue N x := by
  obtain ⟨hu,hr⟩ := mem_filter.mp hx
  have hl := (mem_filter.mp hu).1
  apply lower_sign_exact hl hr hb h1 hc
  apply lt_of_lt_of_le hm
  apply card_le_card
  have hin : struckLabels S x ⊆ lowerBand N.sqrt x := by
    rw [fixed_short_labels hl hr]
    exact filter_subset_filter _ hs
  intro p hp
  obtain ⟨hp,hle⟩ := mem_filter.mp (hin hp)
  exact mem_filter.mpr ⟨hp,hle.trans (outer_cut_ge N)⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
