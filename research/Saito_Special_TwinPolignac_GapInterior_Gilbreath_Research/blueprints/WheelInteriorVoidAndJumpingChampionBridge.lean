import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Saito.TwinPolignac.GapInterior

private theorem rails {p : ℕ} (hp : Nat.Prime p) (h : 5 ≤ p) :
    p%6=1 ∨ p%6=5 := by
  have h2 : ¬2 ∣ p := fun hd => by
    have := (Nat.dvd_prime_two_le hp (by norm_num : 2 ≤ 2)).mp hd
    linarith
  have h3 : ¬3 ∣ p := fun hd => by
    have := (Nat.dvd_prime_two_le hp (by norm_num : 2 ≤ 3)).mp hd
    linarith
  set r := p%6
  have he : r+6*(p/6)=p := Nat.mod_add_div p 6
  have hr : r<6 := Nat.mod_lt _ (by norm_num)
  interval_cases r
  · exact (h2 ⟨3*(p/6),by linarith⟩).elim
  · exact Or.inl rfl
  · exact (h2 ⟨3*(p/6)+1,by linarith⟩).elim
  · exact (h3 ⟨2*(p/6)+1,by linarith⟩).elim
  · exact (h2 ⟨3*(p/6)+2,by linarith⟩).elim
  · exact Or.inr rfl

theorem no_interior_prime_gap2 {p : ℕ} (hp : 3 ≤ p) (ho : Odd p) :
    ¬ Nat.Prime (p+1) := by
  intro h
  obtain ⟨k,hk⟩ := ho
  have hd : 2 ∣ p+1 := ⟨k+1,by linarith⟩
  have := (Nat.dvd_prime_two_le h (by norm_num : 2 ≤ 2)).mp hd
  linarith

theorem no_interior_prime_gap4 {p r : ℕ} (hp : Nat.Prime p) (h : 5 ≤ p)
    (he : Nat.Prime (p+4)) (hl : p<r) (hu : r<p+4) : ¬Nat.Prime r := by
  intro hr
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hl.le
  have hk : 1 ≤ k := by linarith
  have hk' : k ≤ 3 := by linarith
  rcases rails hp h with a | a <;> rcases rails he (by linarith) with b | b <;>
    rcases rails hr (by linarith) with c | c <;> interval_cases k <;>
    rw [Nat.add_mod,a] at b c <;> norm_num at b c

theorem unique_interior_slot_gap6 {p r : ℕ} (hp : Nat.Prime p) (h : 5 ≤ p)
    (_he : Nat.Prime (p+6)) (hr : Nat.Prime r) (hl : p<r) (hu : r<p+6) :
    (p%6=1 ∧ r=p+4) ∨ (p%6=5 ∧ r=p+2) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hl.le
  have hk : 1 ≤ k := by linarith
  have hk' : k ≤ 5 := by linarith
  rcases rails hp h with a | a <;> rcases rails hr (by linarith) with c | c <;>
    interval_cases k <;> rw [Nat.add_mod,a] at c <;> norm_num [a] at c ⊢

theorem primorial_wheel_interior_coprime_count {a W : ℕ} (hw : 2 ≤ W)
    (ha : Nat.Coprime a W) :
    ((Finset.Ioo a (a+W)).filter (Nat.Coprime W)).card=W.totient-1 := by
  let s := (Finset.Ico a (a+W)).filter (Nat.Coprime W)
  have hm : a ∈ s := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Ico.mpr ⟨le_rfl,by linarith⟩,ha.symm⟩
  have eqn : (Finset.Ioo a (a+W)).filter (Nat.Coprime W)=s.erase a := by
    ext x
    simp only [s,Finset.mem_filter,Finset.mem_erase,Finset.mem_Ioo,Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hx,hu⟩,hc⟩
      exact ⟨hx.ne',⟨hx.le,hu⟩,hc⟩
    · rintro ⟨hne,⟨hx,hu⟩,hc⟩
      exact ⟨⟨lt_of_le_of_ne hx (Ne.symm hne),hu⟩,hc⟩
  rw [eqn,Finset.card_erase_of_mem hm]
  exact congrArg (fun n : ℕ => n-1) (Nat.filter_coprime_Ico_eq_totient W a)

end Saito.TwinPolignac.GapInterior
