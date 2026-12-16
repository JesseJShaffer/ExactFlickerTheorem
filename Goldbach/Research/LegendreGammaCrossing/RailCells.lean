import Goldbach.Research.LegendreGammaCrossing.InertForm
import Goldbach.Research.LegendreGammaCrossing.InertSingleton
import Goldbach.Research.LegendreGammaCrossing.InertReturn
import Goldbach.Research.LegendreGammaCrossing.RoundCells
import Goldbach.Research.LegendreGammaCrossing.RoundSingleton
import Goldbach.Research.LegendreGammaCrossing.RoundReturn
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Topologies.PrimeModularSignatures

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar Topologies.PrimeModularSignatures

def railCell (x a b : ℕ) : Prop :=
  if x%12 = 11 then inertCell x a b
  else roundCell (if x%12 = 7 then 3 else 1) x a b

instance railCellRead (x a b : ℕ) : Decidable (railCell x a b) := by
  unfold railCell inertCell roundCell
  split <;> infer_instance

def railCells (N x : ℕ) :=
  (range (N+1) ×ˢ range (N+1)).filter fun v => railCell x v.1 v.2

def railSingleton (x : ℕ) : Prop := ∃ a b, railCell x a b ∧ x.Coprime (2*a*b) ∧
  ∀ c d, railCell x c d → c = a ∧ d = b

variable {N x : ℕ}

theorem rail_cell_read (hx : x ∈ shellSet N) (hn : 2 ≤ N)
    (hr : x%12 ∈ mod12UnitRailsFinset) : railSingleton x ↔ x.Prime := by
  have h3 : 3 < x := by nlinarith [(mem_Ioc.mp hx).1]
  by_cases h : x%12 = 11
  · simpa only [railSingleton,railCell,ite_eq_left h,inertSingleton] using inert_singleton_iff h
  have hw : roundRoute (if x%12 = 7 then 3 else 1) x := by
    by_cases ht : x%12 = 7
    · exact Or.inr ⟨ite_eq_left ht,ht⟩
    refine Or.inl ⟨ite_eq_right ht,?_⟩
    simp only [mod12UnitRailsFinset,mem_insert,mem_singleton,h,ht,or_false] at hr
    rw [←Nat.mod_mod_of_dvd x (by norm_num : 4 ∣ 12)]
    rcases hr with hr|hr <;> rw [hr]
  simpa only [railSingleton,railCell,ite_eq_right h,roundSingleton] using
    round_singleton_iff hw (shell_bounds hx).2 h3

theorem rail_cell_bounds {a b : ℕ} (hx : x ∈ shellSet N) (h : railCell x a b) :
    a ≤ N ∧ b ≤ N := by
  have ht (t : ℕ) (h : t^2 < x) : t ≤ N :=
    le_of_not_gt fun he => (show N*N+2*N < (N+1)^2 by nlinarith).not_ge
      (((Nat.pow_le_pow_left he 2).trans h.le).trans (mem_Ioc.mp hx).2)
  unfold railCell at h
  split at h
  · have hh := (inert_square_span h).1
    have h1 := ht b (by nlinarith)
    exact ⟨h.2.1.le.trans h1,h1⟩
  · obtain ⟨h1,h2⟩ := round_cell_span (by split <;> norm_num) h
    exact ⟨ht _ h1,ht _ h2⟩

theorem mem_rail_cells (hx : x ∈ shellSet N) (v : ℕ × ℕ) :
    v ∈ railCells N x ↔ railCell x v.1 v.2 := by
  rw [railCells,mem_filter,and_iff_right_iff_imp]
  intro h
  obtain ⟨a,b⟩ := rail_cell_bounds hx h
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr a),
    mem_range.mpr (Nat.lt_succ_iff.mpr b)⟩

theorem single_rail_card (hx : x ∈ shellSet N) : railSingleton x ↔
    (∃ v ∈ railCells N x, x.Coprime (2*v.1*v.2)) ∧ (railCells N x).card ≤ 1 := by
  rw [card_le_one]
  constructor
  · rintro ⟨a,b,hc,hu,hs⟩
    have he (v : ℕ × ℕ) (hv : v ∈ railCells N x) : v = (a,b) := by
      obtain ⟨h1,h2⟩ := hs _ _ ((mem_rail_cells hx v).mp hv)
      exact Prod.ext h1 h2
    exact ⟨⟨(a,b),(mem_rail_cells hx _).mpr hc,hu⟩,
      fun v hv w hw => (he v hv).trans (he w hw).symm⟩
  rintro ⟨⟨v,hv,hu⟩,hs⟩
  refine ⟨v.1,v.2,(mem_rail_cells hx v).mp hv,hu,?_⟩
  intro c d h
  have he := hs (c,d) ((mem_rail_cells hx _).mpr h) v hv
  exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
