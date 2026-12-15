import Goldbach.Research.LegendreWaveSurvival.TurnBudget

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

/-- Intervals on the common ruler, including the whole multiple-point boundary. -/
def turnsFrom (a : ℕ) : Prop := ∀ i w : ℕ, a ≤ i → w ≤ i → i ≤ 4*w →
    ∃ p : ℕ, 210*i < p ∧ p ≤ 210*(i+w) ∧ p.Prime

theorem turn_step {a b p : ℕ} (next : turnsFrom b) (hp : p.Prime)
    (hl : 210*(b-1) < p) (hu : p ≤ 210*(a+(a+3)/4)) : turnsFrom a := by
  intro i w hi hwi hiw
  rcases lt_or_ge i b with h | h
  · have hb : i ≤ b - 1 := Nat.le_sub_one_of_lt h
    have hw : (a+3)/4 ≤ w := Nat.lt_succ_iff.mp
      ((Nat.div_lt_iff_lt_mul (by norm_num : 0 < 4)).mpr (by linarith))
    exact ⟨p,lt_of_le_of_lt (Nat.mul_le_mul_left _ hb) hl,hu.trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add hi hw)),hp⟩
  · exact next i w h hwi hiw

theorem firstTurn10349 : turnsFrom 10349 :=
  fun _ _ hi hwi hiw => live_turns (by linarith) hwi hiw

theorem firstTurn8279 : turnsFrom 8279 :=
  turn_step (p := 2173243) firstTurn10349 (by norm_num) (by norm_num) (by norm_num)

theorem firstTurn6623 : turnsFrom 6623 :=
  turn_step (p := 1738589) firstTurn8279 (by norm_num) (by norm_num) (by norm_num)

theorem firstTurn5298 : turnsFrom 5298 :=
  turn_step (p := 1390813) firstTurn6623 (by norm_num) (by norm_num) (by norm_num)

theorem firstTurn4238 : turnsFrom 4238 :=
  turn_step (p := 1112569) firstTurn5298 (by norm_num) (by norm_num) (by norm_num)

theorem firstTurn3390 : turnsFrom 3390 :=
  turn_step (p := 889963) firstTurn4238 (by norm_num) (by norm_num) (by norm_num)

theorem firstTurn2712 : turnsFrom 2712 :=
  turn_step (p := 711899) firstTurn3390 (by norm_num) (by norm_num) (by norm_num)

theorem firstTurn2169 : turnsFrom 2169 :=
  turn_step (p := 569507) firstTurn2712 (by norm_num) (by norm_num) (by norm_num)

theorem firstTurn1735 : turnsFrom 1735 :=
  turn_step (p := 455489) firstTurn2169 (by norm_num) (by norm_num) (by norm_num)

theorem firstTurn1388 : turnsFrom 1388 :=
  turn_step (p := 364349) firstTurn1735 (by norm_num) (by norm_num) (by norm_num)

theorem firstTurn1110 : turnsFrom 1110 :=
  turn_step (p := 291457) firstTurn1388 (by norm_num) (by norm_num) (by norm_num)

theorem firstTurn888 : turnsFrom 888 :=
  turn_step (p := 233083) firstTurn1110 (by norm_num) (by norm_num) (by norm_num)

theorem firstTurn710 : turnsFrom 710 :=
  turn_step (p := 186479) firstTurn888 (by norm_num) (by norm_num) (by norm_num)

theorem firstTurn568 : turnsFrom 568 :=
  turn_step (p := 149099) firstTurn710 (by norm_num) (by norm_num) (by norm_num)

theorem firstTurn454 : turnsFrom 454 :=
  turn_step (p := 119267) firstTurn568 (by norm_num) (by norm_num) (by norm_num)

theorem firstTurn363 : turnsFrom 363 :=
  turn_step (p := 95339) firstTurn454 (by norm_num) (by norm_num) (by norm_num)

theorem firstTurn290 : turnsFrom 290 :=
  turn_step (p := 76213) firstTurn363 (by norm_num) (by norm_num) (by norm_num)

theorem firstTurn232 : turnsFrom 232 :=
  turn_step (p := 60899) firstTurn290 (by norm_num) (by norm_num) (by norm_num)

theorem firstTurn185 : turnsFrom 185 :=
  turn_step (p := 48679) firstTurn232 (by norm_num) (by norm_num) (by norm_num)

theorem firstTurn148 : turnsFrom 148 :=
  turn_step (p := 38839) firstTurn185 (by norm_num) (by norm_num) (by norm_num)

theorem firstTurn118 : turnsFrom 118 :=
  turn_step (p := 31079) firstTurn148 (by norm_num) (by norm_num) (by norm_num)

theorem firstTurn94 : turnsFrom 94 :=
  turn_step (p := 24767) firstTurn118 (by norm_num) (by norm_num) (by norm_num)

theorem firstTurn75 : turnsFrom 75 :=
  turn_step (p := 19739) firstTurn94 (by norm_num) (by norm_num) (by norm_num)

theorem firstTurn60 : turnsFrom 60 :=
  turn_step (p := 15749) firstTurn75 (by norm_num) (by norm_num) (by norm_num)

theorem firstTurn48 : turnsFrom 48 :=
  turn_step (p := 12589) firstTurn60 (by norm_num) (by norm_num) (by norm_num)

theorem firstTurn38 : turnsFrom 38 :=
  turn_step (p := 10079) firstTurn48 (by norm_num) (by norm_num) (by norm_num)

theorem firstTurn30 : turnsFrom 30 :=
  turn_step (p := 7963) firstTurn38 (by norm_num) (by norm_num) (by norm_num)

theorem firstTurn24 : turnsFrom 24 :=
  turn_step (p := 6299) firstTurn30 (by norm_num) (by norm_num) (by norm_num)

theorem firstTurn19 : turnsFrom 19 :=
  turn_step (p := 5039) firstTurn24 (by norm_num) (by norm_num) (by norm_num)

theorem firstTurn15 : turnsFrom 15 :=
  turn_step (p := 3989) firstTurn19 (by norm_num) (by norm_num) (by norm_num)

theorem firstTurn12 : turnsFrom 12 :=
  turn_step (p := 3137) firstTurn15 (by norm_num) (by norm_num) (by norm_num)

theorem firstTurn9 : turnsFrom 9 :=
  turn_step (p := 2503) firstTurn12 (by norm_num) (by norm_num) (by norm_num)

theorem firstTurn7 : turnsFrom 7 :=
  turn_step (p := 1889) firstTurn9 (by norm_num) (by norm_num) (by norm_num)

theorem firstTurn5 : turnsFrom 5 :=
  turn_step (p := 1459) firstTurn7 (by norm_num) (by norm_num) (by norm_num)

theorem firstTurn4 : turnsFrom 4 :=
  turn_step (p := 1049) firstTurn5 (by norm_num) (by norm_num) (by norm_num)

theorem firstTurn3 : turnsFrom 3 :=
  turn_step (p := 839) firstTurn4 (by norm_num) (by norm_num) (by norm_num)

theorem firstTurn2 : turnsFrom 2 :=
  turn_step (p := 619) firstTurn3 (by norm_num) (by norm_num) (by norm_num)

theorem firstTurn1 : turnsFrom 1 :=
  turn_step (p := 419) firstTurn2 (by norm_num) (by norm_num) (by norm_num)


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
