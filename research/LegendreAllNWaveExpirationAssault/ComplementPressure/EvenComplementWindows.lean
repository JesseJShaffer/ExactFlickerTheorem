import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N p q u v : ℕ}

/-- Separation at the upper grid edge. -/
theorem root_gap_budget (hn : 64 ≤ N) :
    N*gridRoot N + (N.sqrt+1)*(gridRoot N)^2 ≤ N*N := by
  let s := N.sqrt
  let z := gridRoot N
  have hs : 8 ≤ s := Nat.le_sqrt.mpr hn
  have he : 2*s ≤ z := by
    apply le_icbrtNat_of_cube_le
    calc
      (2*s)^3 = 8*(s*s*s) := by ring
      _ ≤ s*(s*s*s) := Nat.mul_le_mul_right _ hs
      _ = s*s*(s*s) := by ring
      _ ≤ N*N := Nat.mul_le_mul (Nat.sqrt_le N) (Nat.sqrt_le N)
      _ ≤ _ := Nat.le_add_right ..
  have hz : z^3 ≤ N*N+2*N := (icbrtNat_spec _).1
  have hu : N < (s+1)*(s+1) := Nat.lt_succ_sqrt N
  have h1 : 8*(z+2) ≤ 9*z := by linarith
  have h2 : 9*N ≤ 8*(s-1)*(2*s) := by
    have h := Nat.sub_add_cancel (show 1 ≤ s by linarith)
    nlinarith
  have h3 := Nat.mul_le_mul h2 (le_refl z)
  have h4 := Nat.mul_le_mul_left (8*(s-1)) he
  have h5 := Nat.mul_le_mul_right z h4
  have h6 := Nat.mul_le_mul_left N h1
  have h7 : (s-1+(s+1))*z^2 ≤ z*z^2 := by
    have h : s-1+(s+1) = 2*s := by
      have := Nat.sub_add_cancel (show 1 ≤ s by linarith)
      linarith
    rw [h]
    exact Nat.mul_le_mul_right _ he
  change N*z+(s+1)*z^2 ≤ N*N
  nlinarith only [h3,h5,h6,h7,hz]

/-- Two different odd columns give separated intervals on the E axis.
No primality assumption on their cofactors is involved. -/
theorem even_label_gap (hn : 64 ≤ N) (hp : Odd p) (hq : Odd q)
    (hl : p < q) (hz : q ≤ gridRoot N)
    (hx : p*u ∈ shellSet N) (hy : q*v ∈ shellSet N) :
    q+v+2*N.sqrt < p+u := by
  have hg := root_gap_budget hn
  have h2 : p+2 ≤ q := by
    obtain ⟨a,ha⟩ := hp
    obtain ⟨c,hc⟩ := hq
    have : a+1 ≤ c := show a < c by linarith
    linarith
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h2
  have hpq : p*q ≤ (gridRoot N)^2 := (Nat.mul_le_mul (hl.le.trans hz) hz).trans_eq (sq _).symm
  have h4 : p*q ≤ N*N := Nat.mul_le_mul (hl.le.trans (hz.trans (grid_root_le N)))
    (hz.trans (grid_root_le N))
  by_contra! h
  have hu : u ≤ v+2*N.sqrt+2+d := by linarith
  have h5 := Nat.mul_le_mul_left (p*q) hu
  have h6 := Nat.mul_lt_mul_of_pos_right (mem_Ioc.mp hx).1 (Nat.zero_lt_of_lt hl)
  have h7 := Nat.mul_le_mul_left p (mem_Ioc.mp hy).2
  have h8 := Nat.mul_le_mul_left (2*N.sqrt+2) hpq
  have h9 := Nat.mul_le_mul_right d h4
  have hf := Nat.mul_le_mul_left (2*N) (hl.le.trans hz)
  have ha := congrArg (fun i => N*N*i) hd
  nlinarith only [hg,h5,h6,h7,h8,h9,hf,ha]

theorem even_label_diameter (hp : N.sqrt < p) (hu : Odd u) (hv : Odd v)
    (hx : p*u ∈ shellSet N) (hy : p*v ∈ shellSet N) :
    p+u ≤ p+v+2*N.sqrt := by
  by_contra! h
  have he : v+2*(N.sqrt+1) ≤ u := by
    obtain ⟨a,ha⟩ := hu
    obtain ⟨c,hc⟩ := hv
    have : c+N.sqrt+1 ≤ a := show c+N.sqrt < a by linarith
    linarith
  nlinarith only [Nat.mul_le_mul_left p he, Nat.lt_succ_sqrt N,
    Nat.mul_le_mul_right (N.sqrt+1) hp, (mem_Ioc.mp hx).2,(mem_Ioc.mp hy).1]

/-- The full midpoint key can be read from proximity of even complements. -/
theorem even_label_same_column (hn : 64 ≤ N)
    (hp : Odd p) (hq : Odd q) (hu : Odd u) (hv : Odd v)
    (hs : N.sqrt < p) (hz : p ≤ gridRoot N) (hz' : q ≤ gridRoot N)
    (hx : p*u ∈ shellSet N) (hy : q*v ∈ shellSet N) :
    p = q ↔ p+u ≤ q+v+2*N.sqrt ∧ q+v ≤ p+u+2*N.sqrt := by
  constructor
  · rintro rfl
    exact ⟨even_label_diameter hs hu hv hx hy,even_label_diameter hs hv hu hy hx⟩
  rintro ⟨h,k⟩
  exact le_antisymm (le_of_not_gt fun l => k.not_gt (even_label_gap hn hq hp l hz hy hx))
    (le_of_not_gt fun l => h.not_gt (even_label_gap hn hp hq l hz' hx hy))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
