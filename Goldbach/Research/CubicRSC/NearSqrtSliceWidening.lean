module

public import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
public import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
public import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CubicRSCTrapezoidGrammar

@[expose] public section

open Finset

def yLower (N δ : ℕ) := 2*N*(δ-1)+δ*δ
def yUpper (N δ : ℕ) := 2*N*δ+δ*δ
def yBandMin (N δ : ℕ) := Nat.sqrt (yLower N δ - 1) + 1
def yBandMax (N δ : ℕ) := Nat.sqrt (yUpper N δ - 1)
def oddColumn (N p : ℕ) := (Ioc (N*N/p) ((N*N+2*N)/p)).filter fun u => u % 2 = 1

variable {N δ y M p : ℕ}

theorem band_edges (N : ℕ) (hd : 1 ≤ δ) :
    1 ≤ yLower N δ ∧ yUpper N δ = yLower N δ + 2*N := by
  unfold yLower yUpper
  constructor
  · nlinarith [Nat.zero_le (2*N*(δ-1))]
  · linarith [congrArg (fun k => 2*N*k) (Nat.sub_add_cancel hd)]

theorem yBand_iff (hd : 1 ≤ δ) :
    y ∈ Icc (yBandMin N δ) (yBandMax N δ) ↔
      yLower N δ ≤ y*y ∧ y*y < yUpper N δ := by
  obtain ⟨hl,he⟩ := band_edges N hd
  rw [mem_Icc, yBandMin, yBandMax, Nat.succ_le_iff, Nat.sqrt_lt, Nat.le_sqrt]
  have hh := Nat.sub_add_cancel (show 1 ≤ yUpper N δ by linarith)
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith [Nat.sub_add_cancel hl]

theorem screened_band {W : ℕ} (hW : 2 ∣ W) (hd : 1 ≤ δ) :
    (δ,y) ∈ trapezoidPairs W N ↔ y ∈ Icc (yBandMin N δ) (yBandMax N δ) ∧
      1 < N+δ-y ∧ (N+δ-y).Coprime W ∧ (N+δ+y).Coprime W := by
  rw [mem_trapezoid hW,yBand_iff hd]
  refine ⟨fun h => ⟨⟨h.2.2.2.1,h.2.2.2.2.1⟩,h.2.2.1,h.2.2.2.2.2⟩,?_⟩
  rintro ⟨⟨hl,hu⟩,hp,hc⟩
  exact ⟨hd,by nlinarith [(band_edges N hd).1],hp,hl,hu,hc⟩

/-- Integer rounding costs at most two at the endpoints, including empty bands. -/
theorem yBand_width_cross_mul_lower (N δ : ℕ) (_hN : 1 ≤ N) (hd : 1 ≤ δ) :
    N < (yBandMax N δ - yBandMin N δ + 2) * (yBandMax N δ + 1) := by
  obtain ⟨hl,he⟩ := band_edges N hd
  let a := Nat.sqrt (yLower N δ-1)
  let b := yBandMax N δ
  have ha : a*a < yLower N δ := by
    have h := Nat.sqrt_le (yLower N δ-1)
    exact lt_of_le_of_lt h (Nat.sub_lt hl (by norm_num))
  have hb : yUpper N δ ≤ (b+1)*(b+1) := by
    have h : yUpper N δ-1 < (b+1)*(b+1) := Nat.lt_succ_sqrt _
    linarith [Nat.sub_add_cancel (show 1 ≤ yUpper N δ by linarith)]
  have hs : 2*N+a*a < (b+1)*(b+1) := by linarith
  change N < (b-(a+1)+2)*(b+1)
  have hv := Nat.mul_le_mul_right (b+1) (show b+1 ≤ b-(a+1)+2+a by
    linarith [le_tsub_add (a := a+1) (b := b)])
  linarith only [hs,hv,two_mul_le_add_sq a (b+1)]

theorem tip_width (hN : 1 ≤ N) (hd : 1 ≤ δ) (ht : 2*δ ≤ N.sqrt) :
    N.sqrt.sqrt ≤ yBandMax N δ - yBandMin N δ + 3 := by
  let t := N.sqrt.sqrt
  let b := yBandMax N δ
  have hs := Nat.sqrt_le N
  have ht2 : t*t ≤ N.sqrt := Nat.sqrt_le _
  have hb : b*b < 2*N*δ+δ*δ := by
    have h : b*b ≤ yUpper N δ - 1 := Nat.sqrt_le _
    unfold yUpper at h
    nlinarith [Nat.sub_add_cancel (show 1 ≤ 2*N*δ+δ*δ by nlinarith)]
  have hc : b*b ≤ N*N.sqrt + N := by nlinarith
  have htb : t*b < N+N.sqrt := by
    apply Topologies.GeometricTopologies.lt_of_mul_self_lt_mul_self
    nlinarith only [Nat.mul_le_mul ht2 hc, Nat.mul_le_mul_left N hs,
      Nat.mul_pos hN (show 0 < N.sqrt by linarith), Nat.zero_le (N.sqrt*N.sqrt)]
  have hl : N.sqrt ≤ b := Nat.le_sqrt.mpr (by
    unfold yUpper; exact Nat.le_sub_one_of_lt (by nlinarith))
  have h := yBand_width_cross_mul_lower N δ hN hd
  change t ≤ b - yBandMin N δ + 3
  change N < (b - yBandMin N δ + 2) * (b+1) at h
  by_contra! he
  nlinarith [Nat.sqrt_le_self N.sqrt, Nat.mul_le_mul_right (b+1)
    (show b - yBandMin N δ + 4 ≤ t from he), show t ≤ N.sqrt from Nat.sqrt_le_self _]

theorem tip_source (hd : 1 ≤ δ) (ht : 2*δ ≤ N.sqrt)
    (hy : y ∈ Icc (yBandMin N δ) (yBandMax N δ)) : N < 2*(N+δ-y) := by
  have h : y*y < 2*N*δ+δ*δ := ((yBand_iff hd).mp hy).2
  have h4 : 4*δ ≤ N := by nlinarith [Nat.sqrt_le N]
  have he : 2*y < N+2*δ := Topologies.GeometricTopologies.lt_of_mul_self_lt_mul_self
    (by nlinarith)
  linarith [le_tsub_add (a := y) (b := N+δ)]

/-- Only odd slots count. The unrestricted integer column can contain three slots. -/
theorem oddColumn_at_most_two (hp : N < 2*p) : (oddColumn N p).card ≤ 2 := by
  by_cases h : (oddColumn N p).Nonempty
  · obtain ⟨a,ha,hmin⟩ := exists_min_image _ id h
    apply le_trans (card_le_card (t := ({a,a+2} : Finset ℕ)) ?_) card_le_two
    intro b hb
    have hlo := (mem_Ioc.mp (mem_filter.mp ha).1).1
    have hhi := (mem_Ioc.mp (mem_filter.mp hb).1).2
    have hp0 : 0 < p := by linarith
    have hd : b < a+4 := by
      by_contra! he
      nlinarith [(Nat.div_lt_iff_lt_mul hp0).mp hlo,(Nat.le_div_iff_mul_le hp0).mp hhi]
    have hl : a ≤ b := hmin _ hb
    obtain ⟨i,hi⟩ := Nat.odd_iff.mpr (mem_filter.mp ha).2
    obtain ⟨j,hj⟩ := Nat.odd_iff.mpr (mem_filter.mp hb).2
    simp only [mem_insert,mem_singleton]
    rcases eq_or_lt_of_le hl with he | he
    · exact Or.inl he.symm
    · have hj1 : i < j := by linarith
      have hj2 : j < i+2 := by linarith
      exact Or.inr (by linarith [Nat.succ_le_of_lt hj1,Nat.le_of_lt_succ hj2])
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty]; exact Nat.zero_le _

theorem bilateral_exclusion_two_residues (_hp : p.Prime) (_hp2 : 2 < p) (hy : y ≤ M) :
    (¬p ∣ M-y ∧ ¬p ∣ M+y) ↔ (y % p ≠ M % p ∧ (y+M) % p ≠ 0) := by
  rw [← Nat.modEq_iff_dvd' hy, Nat.dvd_iff_mod_eq_zero, add_comm M]
  rfl

theorem tail_odd_residue {W z : ℕ} (h : (δ,y) ∈ zRoughTrapezoids W N z)
    (hW : 2 ∣ W) (hp : p ∈ pulseBank z) (ho : 2 < p) :
    y % p ≠ (N+δ) % p ∧ (y+(N+δ)) % p ≠ 0 := by
  obtain ⟨ha,_,hl,hu⟩ := mem_filter.mp h
  have hd : 1 < N+δ-y := (mem_trapezoid hW).mp ha |>.2.2.1
  exact (bilateral_exclusion_two_residues (mem_filter.mp hp).2 ho
    (Nat.lt_of_sub_pos (by linarith : 0 < N+δ-y)).le).mp ⟨hl p hp,hu p hp⟩

/-- In the Jh split the half-gap is the local radius. The shell lift is M-N. -/
theorem jh_near_alignment (hy : y ≤ M) :
    (M+y < 2*(M-y) ↔ 3*y < M) ∧ (M+y = 2*(M-y) ↔ 3*y = M) ∧
    (2*(M-y) ≤ M+y ↔ M ≤ 3*y) := by
  have := Nat.sub_add_cancel hy
  refine ⟨?_,?_,?_⟩ <;> constructor <;> intro h <;> linarith

theorem jh_half_gap_boundary {u δ : ℕ} (hd : δ ≤ M) (hdp : p = M-δ) (hdu : u = M+δ) :
    u = 2*p ↔ 3*δ = M := by
  rw [hdp,hdu]
  exact (jh_near_alignment hd).2.1

open Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard

/-- Transport the radial cut on each actual hit to its placed quotient. -/
theorem placed_slice {W : ℕ} (hw : 1 ≤ W) (hW : 2 ∣ W)
    (hb : (δ,y) ∈ trapezoidPairs W N) :
    ∃ g : WaveShearQuotientWitness, g.A = W ∧ g.cardinal = area N (δ,y) ∧
      g.d = N+δ-y ∧ g.u_cof = N+δ+y ∧ g.isZeroFiberHit ∧
      (g.u_cof < 2*g.d ↔ 3*y < N+δ) := by
  have hd : 1 < N+δ-y := (mem_trapezoid hW).mp hb |>.2.2.1
  have he : area N (δ,y) = (N+δ-y)*(N+δ+y) := (sides_read hW hb).2.2.1
  obtain ⟨g,ha,hp,hx,_⟩ := mkWaveShearQuotientWitness W hw (N+δ-y) hd.le (area N (δ,y))
  have hg : g.isZeroFiberHit := (zeroFiberHit_iff_dvd g).mpr (by
    rw [hp,hx,he]; exact dvd_mul_right _ _)
  have hu : g.u_cof = N+δ+y := Nat.eq_of_mul_eq_mul_left g.hd (by rw [← hg.2,hx,he,hp])
  refine ⟨g,ha,hx,hp,hu,hg,?_⟩
  rw [hu,hp]
  exact (jh_near_alignment (Nat.lt_of_sub_pos (by linarith : 0 < N+δ-y)).le).1

theorem odd_near_boundary_excluded {W : ℕ} (hW : 2 ∣ W)
    (hb : (δ,y) ∈ trapezoidPairs W N) : 3*y ≠ N+δ := by
  obtain ⟨_,_,hd,_,_,_,hu⟩ := (mem_trapezoid hW).mp hb
  have ho := Nat.coprime_two_right.mp (hu.of_dvd_right hW)
  intro he
  have h := (jh_near_alignment (Nat.lt_of_sub_pos (by linarith : 0 < N+δ-y)).le).2.1.mpr he
  rw [Nat.odd_iff,h] at ho
  simp at ho

/-- The first allowed lower side bounds every lift, without looping through a prime list. -/
theorem tail_lift_cap {W z : ℕ} (hW : 2 ∣ W)
    (h : (δ,y) ∈ zRoughTrapezoids W N z) :
    2*(z+1)*(N+δ) ≤ N*N+2*N+(z+1)*(z+1) := by
  obtain ⟨hb,hz,_⟩ := mem_filter.mp h
  let d := N+δ-y
  let u := N+δ+y
  have hd : z+1 ≤ d := hz
  have hu : d < u := (mem_factorPairs.mp (sides_read hW hb).1).2.2
  have hx : d*u ≤ N*N+2*N :=
    (mem_Ioc.mp (mem_filter.mp (mem_factorPairs.mp (sides_read hW hb).1).1).1).2
  have hs : d+u = 2*(N+δ) := by
    have hy : y ≤ N+δ := (Nat.lt_of_sub_pos (show 0 < N+δ-y from
      Nat.lt_of_lt_of_le (Nat.succ_pos z) hd)).le
    unfold d u
    linarith [Nat.sub_add_cancel hy]
  have h1 := Nat.sub_add_cancel hd
  have h2 := Nat.mul_le_mul_left (d-(z+1)) (hd.trans hu.le)
  linarith only [hx,h2,congrArg (fun a => a*u) h1,congrArg (fun a => a*(z+1)) h1,
    congrArg (fun a => a*(z+1)) hs]

theorem radial_tail_window {W z : ℕ} (hW : 2 ∣ W) (hd : 1 ≤ δ) :
    (δ,y) ∈ zRoughTrapezoids W N z ↔
    y ∈ Icc (yBandMin N δ) (yBandMax N δ) ∧ 1 < N+δ-y ∧
      (N+δ-y).Coprime W ∧ (N+δ+y).Coprime W ∧ z < N+δ-y ∧
      isZRough z (N+δ-y) ∧ isZRough z (N+δ+y) := by
  rw [zRoughTrapezoids,mem_filter,screened_band hW hd]
  simp only [sides,and_assoc]

end

end ExactFlickerTheorem.Research.CubicRSCTrapezoidGrammar
