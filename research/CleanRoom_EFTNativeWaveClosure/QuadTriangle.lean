module

public import QuadPulse

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



open PrimePulseGenerator.PrimePulseGeneratorSource (bPulse)
def quadMean (h : ℕ) := ∑ d ∈ Finset.Icc 1 h,quadCoef h d

theorem quad_triangle_error {q h : ℕ} (hq : 0 < q) (L N : ℕ) :
    |phaseTriangle L N (quadRay h q)-quadMean h*(N:ℚ)^2| ≤
      (q:ℚ)^2*h^2/2 := by
  let P (d x : ℕ) := (↑(q*d:ℕ):ℚ)*↑(bPulse (q*d) x 0)
  have hs : phaseTriangle L N (quadRay h q) =
      phaseTriangle L N (fun x => ∑ d ∈ Finset.Icc 1 h, quadCoef h d*P d x) := by
    unfold phaseTriangle
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact quad_wave_lift h hq (Nat.succ_pos _)
  rw [hs,triangle_exchange,quadMean,Finset.sum_mul,← Finset.sum_sub_distrib]
  have he : ∑ _d ∈ Finset.Icc 1 h,(q:ℚ)^2*h/2 = (q:ℚ)^2*h^2/2 := by
    rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    ring
  rw [← he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [← mul_sub]
  exact quad_pulse_price hq (Finset.mem_Icc.mp hd).1 L N

def quadTaper (h m : ℕ) : ℚ := 1/(m:ℚ)-1/(h:ℚ)

theorem quad_taper_pos {m h : ℕ} (hm : m ∈ Finset.Icc 1 h) : 0 ≤ quadTaper h m := by
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hm
  exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h2))

theorem quad_taper_sum {h d : ℕ} (hd : 0 < d) :
    (∑ m ∈ taperHits h d, quadTaper h m)*(d:ℚ)=slotG h d := by
  have hf : (∑ m ∈ taperHits h d, quadTaper h m)*(d:ℚ) =
      ∑ i ∈ Finset.Icc 1 (h/d),(1/(i:ℚ)-d/(h:ℚ)) := by
    rw [Finset.sum_mul]
    symm
    refine Finset.sum_bij (fun i _ => d*i) ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd ha,
        by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hb⟩,dvd_mul_right _ _⟩
    · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hd he
    · intro m hm
      obtain ⟨hm,hv⟩ := Finset.mem_filter.mp hm
      have hb := Finset.mem_Icc.mp hm
      exact ⟨m/d,Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hb.1 hv) hd,
        Nat.div_le_div_right hb.2⟩,Nat.mul_div_cancel' hv⟩
    intro i hi
    have ha : 0 < i := (Finset.mem_Icc.mp hi).1
    have hh' : 0 < h := (Nat.mul_pos ha hd).trans_le
      ((Nat.le_div_iff_mul_le hd).mp (Finset.mem_Icc.mp hi).2)
    rw [quadTaper,Nat.cast_mul]
    field_simp
  rw [hf,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,
    ← mul_div_assoc,slotG,slotH]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
