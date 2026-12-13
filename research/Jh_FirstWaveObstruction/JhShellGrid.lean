module

public import Topologies.CoordinateGridTopology
public import LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.FirstWave

@[expose] public section

open LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves
open Topologies.CoordinateGridTopology

def markStart (W N : ℕ) := waveIndex0 W (N*N) + 1

def markHeight (W N : ℕ) := waveIndex0 W ((N+1)*(N+1)) - markStart W N

/-- The right mark may equal the next square. The left mark must
strictly exceed the lower square, even in residue zero. -/
theorem whole_marks_iff {W N t h : ℕ} (hw : 0 < W) :
    N*N < t*W ∧ (t+h)*W ≤ (N+1)*(N+1) ↔
    markStart W N ≤ t ∧ t+h ≤ waveIndex0 W ((N+1)*(N+1)) := by
  unfold markStart waveIndex0
  rw [← Nat.lt_iff_add_one_le,Nat.div_lt_iff_lt_mul hw,Nat.le_div_iff_mul_le hw]

theorem shell_contains_iff {W N h : ℕ} (hw : 0 < W) (hh : 0 < h) :
    (∃ t, N*N < t*W ∧ (t+h)*W ≤ (N+1)*(N+1)) ↔ h ≤ markHeight W N := by
  unfold markHeight
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨ha,hb⟩ := (whole_marks_iff hw).mp ht
    exact Nat.le_sub_of_add_le' (by linarith)
  · intro he
    refine ⟨markStart W N,(whole_marks_iff hw).mpr ⟨le_rfl,?_⟩⟩
    have hi := Nat.sub_add_cancel (Nat.lt_of_sub_pos (hh.trans_le he)).le
    linarith

theorem mark_fit {W N h : ℕ} (hw : 0 < W) (hh : 0 < h) (he : h ≤ markHeight W N) :
    N*N < markStart W N * W ∧ (markStart W N + h)*W ≤ (N+1)*(N+1) := by
  obtain ⟨t,ht⟩ := (shell_contains_iff hw hh).mpr he
  obtain ⟨hs,hi⟩ := (whole_marks_iff hw).mp ht
  exact (whole_marks_iff hw).mpr ⟨le_rfl,by linarith⟩

/-- #010 transports the quotient of the lower square to the upper
square. The count works even before the first whole wave fits. -/
theorem square_grid_transport {W : ℕ} (hw : 0 < W) (N : ℕ) :
    waveIndex0 W ((N+1)*(N+1)) =
    waveIndex0 W (N*N) + ((N*N)%W + 2*N+1)/W := by
  have he := ofGridCoord_toGridCoord hw (N*N)
  change W*(N*N/W)+(N*N)%W = N*N at he
  unfold waveIndex0
  conv_lhs =>
    rw [show (N+1)*(N+1) = W*(N*N/W) + ((N*N)%W + 2*N+1) by nlinarith,
      Nat.mul_add_div hw]

theorem mark_height_raw {W : ℕ} (hw : 0 < W) (N : ℕ) :
    markHeight W N = ((N*N)%W + 2*N+1)/W - 1 := by
  unfold markHeight
  rw [square_grid_transport hw,markStart,Nat.add_sub_add_left]

/-- The full quotient includes the carry on the squared slot. For m=0,
use mark_height_raw so subtraction by one occurs after division. -/
theorem mark_height_carry {W N : ℕ} (hw : 0 < W) (hn : W ≤ N) :
    let c := toGridCoord W hw N
    let m := c.t_wave
    let a := c.r_slot
    markHeight W N = 2*m - 1 + ((a*a)%W + 2*a + 1)/W := by
  let c := toGridCoord W hw N
  have he : W*c.t_wave + c.r_slot = N := ofGridCoord_toGridCoord hw N
  have hm : 1 ≤ c.t_wave := Nat.div_pos hn hw
  have hs : (N*N)%W = (c.r_slot*c.r_slot)%W := Nat.mul_mod N N W
  have hb : (N*N)%W + 2*N+1 = W*(2*c.t_wave) +
      ((c.r_slot*c.r_slot)%W + 2*c.r_slot + 1) := by rw [hs]; linarith
  change markHeight W N = 2*c.t_wave-1 + ((c.r_slot*c.r_slot)%W+2*c.r_slot+1)/W
  rw [mark_height_raw hw,hb,Nat.mul_add_div hw,add_comm (2*c.t_wave),
    Nat.add_sub_assoc (show 1 ≤ 2*c.t_wave by linarith),add_comm]

/-- Subdivision into half-width bands gives every height, including the
even heights omitted by taking only the floor of N/W. -/
theorem half_width_fit {W N h : ℕ} (hw : 0 < W) (he : (h+1)*W ≤ 2*N) :
    h ≤ markHeight W N := by
  rw [mark_height_raw hw]
  apply Nat.le_sub_of_add_le
  rw [Nat.le_div_iff_mul_le hw]
  linarith [Nat.zero_le ((N*N)%W)]

theorem three_half_bands {W N : ℕ} (hw : 0 < W) :
    (3*W ≤ 2*N → 2 ≤ markHeight W N) ∧
    (2*W ≤ N → 3 ≤ markHeight W N) ∧
    (5*W ≤ 2*N → 4 ≤ markHeight W N) :=
  ⟨fun he => half_width_fit hw he,fun he => half_width_fit hw (by linarith),
    fun he => half_width_fit hw he⟩

theorem option_c_fit {W N m : ℕ} (hw : 0 < W) (hm : 1 ≤ m) (he : m*W ≤ N) :
    2*m-1 ≤ markHeight W N := by
  apply half_width_fit hw
  rw [Nat.sub_add_cancel (show 1 ≤ 2*m by linarith)]
  nlinarith

end

end ExactFlickerTheorem.Research.FirstWave
