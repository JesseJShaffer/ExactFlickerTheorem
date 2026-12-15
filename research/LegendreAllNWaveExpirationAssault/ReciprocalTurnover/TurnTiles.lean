import Goldbach.Research.LegendreReciprocalBands.ReciprocalPlacedPairs
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootTower
import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar LegendreClosure.KRootReciprocalTower
open Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard

/-- On either side of the square cut, the factor outside the tile is fixed. -/
def reciprocalTile (N W d : ℕ) :=
  (Ioc (N*N/d) ((N*N+2*N)/d)).filter (fun u => (d*u).Coprime W)

variable {N W x d e m u p k i : ℕ}

theorem tile_read (hd : 0 < d) :
    u ∈ reciprocalTile N W d ↔ d*u ∈ shellSet N ∧ d.Coprime W ∧ u.Coprime W := by
  simp only [reciprocalTile,mem_filter,mem_Ioc,Nat.div_lt_iff_lt_mul hd,
    Nat.le_div_iff_mul_le hd,shellSet,Nat.coprime_mul_iff_left,mul_comm u d]

theorem tile_reverse (hd : 0 < d) (hu : 0 < u) :
    u ∈ reciprocalTile N W d ↔ d ∈ reciprocalTile N W u := by
  rw [tile_read hd,tile_read hu,mul_comm d,and_congr_right_iff]
  exact fun _ => and_comm

/-- Nesting is by multiplication on the child, with a unique inverse. -/
theorem tile_descend (hd : 0 < d) (hp : 0 < p) :
    u ∈ reciprocalTile N W (d*p) ↔ p*u ∈ reciprocalTile N W d := by
  rw [tile_read (Nat.mul_pos hd hp),tile_read hd,mul_assoc,
    Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left,and_assoc]

theorem tile_return (hd : 0 < d) (hp : 0 < p) :
    (u ∈ reciprocalTile N W d ∧ p ∣ u) ↔
      u/p ∈ reciprocalTile N W (d*p) ∧ p*(u/p) = u := by
  rw [tile_descend hd hp]
  exact ⟨fun h => ⟨by rw [Nat.mul_div_cancel' h.2]; exact h.1,Nat.mul_div_cancel' h.2⟩,
    fun h => ⟨h.2 ▸ h.1,⟨u/p,h.2.symm⟩⟩⟩

theorem tile_decode (hW : 2 ∣ W) (hd : 0 < d) (he : d ≤ N)
    (h : u ∈ reciprocalTile N W d) :
    N < u ∧ oddClip ((N*N+2*N)/u) = d := by
  have hx := (tile_read hd).mp h
  have hl := (reciprocal_shell_cut hx.1).mp he
  have ho := Nat.coprime_two_right.mp
    ((Nat.coprime_mul_iff_left.mpr hx.2).of_dvd_right hW)
  have hh := long_column_address hx.1 ho hl (dvd_mul_left u d)
  rw [mul_comm d u] at hh
  exact ⟨hl,Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt hl) hh⟩

theorem tile_disjoint (hW : 2 ∣ W) (hd : 0 < d) (he : 0 < e)
    (hdN : d ≤ N) (heN : e ≤ N) (hne : d ≠ e) :
    Disjoint (reciprocalTile N W d) (reciprocalTile N W e) :=
  disjoint_left.mpr fun _ ha hb =>
    hne ((tile_decode hW hd hdN ha).2.symm.trans (tile_decode hW he heN hb).2)

/-- Signed numerator of the separation between the open endpoints,
    kept as a natural number inequality. The even-shell outer odd tile
    has d+3 ≤ N and retains at least 5N+3 units. -/
theorem adjacent_tile_spacing {g : ℕ} (h : d+g ≤ N) (he : d+2 ≤ e) :
    (N+1)^2*d + (2*N+1)*g ≤ N^2*e + N := by
  nlinarith only [Nat.mul_le_mul_left (2*N+1) h, Nat.mul_le_mul_left (N^2) he]

theorem even_edge_spacing (hd : d+3 ≤ N) (he : d+2 ≤ e) :
    (N+1)^2*d + (5*N+3) ≤ N^2*e := by
  linarith only [adjacent_tile_spacing hd he]

theorem tile_residues (h : d*u = x) (m : ℕ) :
    x % (d*m) = d*(u%m) ∧ x % (u*m) = u*(d%m) := by
  subst x
  exact ⟨Nat.mul_mod_mul_left _ _ _,by rw [mul_comm d u,Nat.mul_mod_mul_left]⟩

/-- Both signature digits stay at the original wave and slot, including
    when the next peeled prime already divides the previous prefix. -/
theorem recursive_tile_signatures (g : WaveShearQuotientWitness)
    (hg : g.cardinal = x) (hx : x ∈ shellSet N) (hw : x.Coprime g.A)
    (hk : IsKLike k x) (hi : i < k) (m : ℕ) :
    let D := peelPrefixProd x i
    let U := peelCofactor x i
    U ∈ reciprocalTile N g.A D ∧ D ∈ reciprocalTile N g.A U ∧
    (D ≤ N ↔ N < U) ∧
    (g.A*g.t_wave+g.r_slot) % (D*m) = D*(U%m) ∧
    (g.A*g.t_wave+g.r_slot) % (U*m) = U*(D%m) := by
  intro D U
  have h : D*U = x := (ordered_peel_envelope hk hi).1
  have ha : 0 < D*U := h.symm ▸ hk.1
  have hd := Nat.pos_of_mul_pos_right ha
  have hu := Nat.pos_of_mul_pos_left ha
  have ht : U ∈ reciprocalTile N g.A D :=
    (tile_read hd).mpr ⟨by rwa [h],Nat.coprime_mul_iff_left.mp (by rwa [h])⟩
  refine ⟨ht,(tile_reverse hd hu).mp ht,reciprocal_shell_cut ((tile_read hd).mp ht).1,?_⟩
  exact tile_residues (h.trans hg.symm) m

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
