import PowerPhase
import PowerSubsets
import PowerBands
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Topologies.Domains.ExactExponentDomains_PrimeEx
variable {x N p q : ℕ} {S : Finset ℕ}

open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

theorem grid_tip_width (hn : 30 ≤ N) : 2*N ≤ gridRoot N^2 := by
  let z := gridRoot N
  have h9 : 9 ≤ z := le_icbrtNat_of_cube_le (by nlinarith)
  have hl : N*N+2*N < (z+1)^3 := (icbrtNat_spec _).2
  have he : 4*(z+1)^3 ≤ (z^2)^2 := calc
    _ ≤ 9*z^3 := by nlinarith only [h9, Nat.mul_le_mul_right z h9,
      Nat.mul_le_mul_right (z^2) h9]
    _ ≤ _ := by nlinarith only [Nat.mul_le_mul_right (z^3) h9]
  change 2*N ≤ z^2
  nlinarith only [he,hl,Nat.zero_le N, Nat.zero_le (z^2)]

theorem distinct_power_values (hx : 1 ≤ x) (hp : p ∈ primeDivisorSupport x)
    (hq : q ∈ primeDivisorSupport x) (he : sourcePower x p = sourcePower x q) : p = q := by
  have hs := source_product_support hx (singleton_subset_iff.mpr hp)
  have ht := source_product_support hx (singleton_subset_iff.mpr hq)
  rw [sourceProduct,prod_singleton,he] at hs
  rw [sourceProduct,prod_singleton] at ht
  exact singleton_injective (hs.symm.trans ht)

/-- Even three different whole blocks packed against the cube cutoff fall
    below the shell. Equality of three values is ruled out by their bases. -/
theorem three_blocks_need_upper (hn : 30 ≤ N) (hx : x ∈ shellSet N)
    (hw : smallOmega x = 3) : 0 < (highPowers N x).card := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
  have h1 := Nat.one_le_of_lt hl
  let F := primeDivisorSupport x
  let z := gridRoot N
  have hf : F.card = 3 := hw
  apply Nat.pos_of_ne_zero
  intro h
  have hv (p : ℕ) (hp : p ∈ F) : sourcePower x p ≤ z := by
    by_contra he
    have hh : p ∈ highPowers N x := mem_sdiff.mpr ⟨hp,fun hc => he (mem_filter.mp hc).2⟩
    rw [card_eq_zero.mp h] at hh
    exact notMem_empty _ hh
  obtain ⟨p,hp,hlt⟩ : ∃ p ∈ F, sourcePower x p < z := by
    by_contra! he
    obtain ⟨a,ha,c,hc,hh⟩ := one_lt_card.mp (show 1 < F.card by rw [hf];norm_num)
    exact hh (distinct_power_values h1 ha hc ((le_antisymm (hv a ha) (he a ha)).trans
      (le_antisymm (hv c hc) (he c hc)).symm))
  have hr : sourceProduct x (F.erase p) ≤ z^2 := calc
    _ ≤ ∏ _q ∈ F.erase p, z := prod_le_prod fun _ hq => hv _ (mem_erase.mp hq).2
    _ = _ := by rw [prod_const,card_erase_of_mem hp,hf]
  have hm : sourceProduct x (F.erase p)*sourcePower x p = x :=
    (prod_erase_mul F (sourcePower x) hp).trans (source_product_all h1)
  have hc : z^3 ≤ N*N+2*N := (icbrtNat_spec _).1
  have hs : x + z^2 ≤ z^3 := calc
    _ ≤ z^2 * sourcePower x p + z^2 := add_le_add_left (hm.ge.trans
      (Nat.mul_le_mul_right _ hr)) _
    _ = z^2 * (sourcePower x p + 1) := by ring
    _ ≤ z^2 * z := Nat.mul_le_mul_left _ hlt
    _ = _ := by ring
  have hw' : 2*N ≤ z^2 := grid_tip_width hn
  linarith only [hl,hc,hs,hw']

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
