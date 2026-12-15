import ExactSpecies.Catalan.CatalanWeightingFunctions
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar
open ExactSpecies.Catalan.CatalanWeightingFunctions

def pronicMeter (n x : ℕ) : ℚ :=
  let c := (n:ℚ)*(n+1)
  (2*c*x-c^2)*|catalanWeightQ x|

theorem meter_placement (n p a : ℕ) :
    pronicMeter n (p*a) =
    let c := (n:ℚ)*(n+1)
    (2*c*(p:ℚ)*a-c^2)*|catalanWeightQ p| * |catalanWeightQ a| := by
  unfold pronicMeter
  rw [catalanWeightQ_mul,abs_mul,Nat.cast_mul]
  dsimp only
  ring

theorem meter_distance {x n : ℕ} (hx : x ∈ shellSet n) (ho : x % 2 = 1) :
    0 ≤ 1-pronicMeter n x ∧ 1-pronicMeter n x ≤ 1/(n:ℚ)^2 := by
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hx
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro e; subst n; simp_all)
  have hn' : 0 < (n:ℚ) := by exact_mod_cast hn
  have hl : (n:ℚ)*n < x := by exact_mod_cast hlo
  have hu : (x:ℚ) ≤ n*n+2*n := by exact_mod_cast hhi
  have hp : 0 < (x:ℚ) := lt_trans (by positivity) hl
  let c := (n:ℚ)*(n+1)
  have hc : |catalanWeightQ x| = 1/(x:ℚ)^2 := by
    unfold catalanWeightQ Topologies.ModularSignatures.chi4Nat
    rw [abs_div, abs_of_nonneg (sq_nonneg (x:ℚ)), ho]
    simp only [beq_iff_eq,one_ne_zero,↓reduceIte]
    split <;> norm_num
  have he : 1-pronicMeter n x = ((x:ℚ)-c)^2/(x:ℚ)^2 := by
    unfold pronicMeter c
    dsimp only
    rw [hc]
    field_simp
    ring
  rw [he]
  refine ⟨by positivity,(div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_⟩
  have hd : ((x:ℚ)-c)^2 ≤ (n:ℚ)^2 := by
    apply sq_le_sq'
    · unfold c; linarith
    · unfold c; linarith
  rw [one_mul]
  refine (mul_le_mul_of_nonneg_right hd (sq_nonneg (n:ℚ))).trans ?_
  rw [←mul_pow]
  exact pow_le_pow_left₀ (by positivity) hl.le 2

theorem catalan_card_bracket {n : ℕ} (hn : 3 ≤ n) (S : Finset ℕ)
    (hs : S ⊆ shellSet n) (ho : ∀ x ∈ S, x % 2 = 1) :
    (S.card:ℚ)-1 < ∑ x ∈ S, pronicMeter n x ∧
    ∑ x ∈ S, pronicMeter n x ≤ (S.card:ℚ) := by
  have hh : (S.card:ℚ) ≤ 2*n := by
    have h := card_le_card hs
    simp [shellSet] at h
    exact_mod_cast h
  have hp : (2:ℚ) < n := by exact_mod_cast show 2 < n from hn
  have h0 := sum_nonneg (s := S) fun x h => (meter_distance (hs h) (ho x h)).1
  have h1 := sum_le_sum (s := S) fun x h => (meter_distance (hs h) (ho x h)).2
  have h2 : (S.card:ℚ)*(1/(n:ℚ)^2) < 1 := by
    rw [←mul_div_assoc, mul_one,div_lt_iff₀ (by positivity)]
    nlinarith
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at h0 h1
  constructor <;> linarith

theorem exterior_odd_once {n a p q : ℕ} (ha : n < a) (hp : Odd p) (hq : Odd q)
    (h : a*p ∈ shellSet n) (k : a*q ∈ shellSet n) : p=q := by
  obtain ⟨i,rfl⟩ := hp
  obtain ⟨j,rfl⟩ := hq
  obtain ⟨h1,h2⟩ := mem_Ioc.mp h
  obtain ⟨k1,k2⟩ := mem_Ioc.mp k
  rcases lt_trichotomy i j with e|e|e
  · nlinarith [Nat.mul_le_mul_left a (show i+1 ≤ j from e)]
  · rw [e]
  · nlinarith [Nat.mul_le_mul_left a (show j+1 ≤ i from e)]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
