module

public import ConductorJoinedFloor

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def conductorEarly (t b c : ℕ) := (b=0 ∧ c=0) ∨ terminalCut t b c

def conductorScope (N J a b : ℕ) (l : Bool) (x : ℕ) : Prop :=
  repScope J a x ∨ slotTerminal N (2^b) x ∨
    (l=true ∧ turnTerminal N (N/2^turnWidth N) x)

instance conductorScopeTest (N J a b : ℕ) (l : Bool) (x : ℕ) :
    Decidable (conductorScope N J a b l x) := by
  unfold conductorScope
  infer_instance

def conductorRest (N J a b : ℕ) (l : Bool) (x : ℕ) : ℚ :=
  if conductorScope N J a b l x then min (taperedDebit N N.factorial x) 0
  else taperedDebit N N.factorial x

def conductorLate (N : ℕ) (l : Bool) (x : ℕ) : ℚ :=
  if l=true then turnPrice N (N/2^turnWidth N) x else 0

theorem conductor_late_pos (N : ℕ) (l : Bool) (x : ℕ) : 0 ≤ conductorLate N l x := by
  unfold conductorLate turnPrice
  split
  · split
    · exact slot_center_nonneg _ (Nat.minFac_pos _)
    exact le_rfl
  exact le_rfl

theorem conductor_residual_row {N J a b x : ℕ} (l : Bool) (hn : 0 < N) (hb : 2^b ≤ N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) :
    taperedDebit N N.factorial x ≤ conductorRest N J a b l x + repCharge N J a x +
      (↑N.factorial:ℚ)*N*terminalPrice N (2^b) x + (↑N.factorial:ℚ)*N*conductorLate N l x := by
  have hz : (0:ℚ) ≤ ↑N.factorial*N := by positivity
  have hp := mul_nonneg hz (terminal_nonneg N (2^b) x)
  have hq := mul_nonneg hz (conductor_late_pos N l x)
  unfold conductorRest repCharge
  by_cases hh : repScope J a x
  · rw [ite_eq_left (show conductorScope N J a b l x from Or.inl hh),ite_eq_left hh,
        min_add_max,add_zero]
    linarith only [hp,hq]
  rw [ite_eq_right hh,add_zero]
  split
  · rename_i hs
    rcases le_total (taperedDebit N N.factorial x) 0 with h|h
    · rw [min_eq_left h]
      linarith only [hp,hq]
    rw [min_eq_right h,zero_add]
    rcases hs.resolve_left hh with he|⟨hl',ht⟩
    · exact (terminal_debit hn hb hl hu he).trans (le_add_of_nonneg_right hq)
    have he := terminal_debit hn le_rfl hl hu ht.1
    rw [terminalPrice,ite_eq_left ht.1] at he
    rw [conductorLate,ite_eq_left hl',turnPrice,ite_eq_left ht]
    exact he.trans (le_add_of_nonneg_left hp)
  linarith only [hp,hq]

theorem conductor_early_price {N b c : ℕ} (hn : 5757600 ≤ Nat.log 2 N)
    (hc : conductorEarly (cubeScale N) b c) (L : ℕ) :
    2^b ≤ N ∧ 1000*cubeClip N L b ≤ c*(N:ℚ) := by
  obtain ⟨ht,ho,_⟩ := cube_scale_range hn
  rcases hc with ⟨rfl,rfl⟩|hh
  · rw [cube_first_clip,Nat.cast_zero,zero_mul,mul_zero]
    exact ⟨(Nat.pow_le_pow_right (by norm_num) (Nat.zero_le _)).trans ho,le_rfl⟩
  refine ⟨?_,cube_partial_clip ht ho hh _⟩
  refine (Nat.pow_le_pow_right (by norm_num) ?_).trans ho
  rcases hh with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> linarith


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
