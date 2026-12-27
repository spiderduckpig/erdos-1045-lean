module

public import Diameter.Defs
public import Diameter.IntervalScoresSmall
public import Diameter.IntervalScoresMedium
public import Diameter.IntervalScoresA
public import Diameter.IntervalScoresB
public import Diameter.IntervalScoresC
public import Diameter.IntervalScoresD
public import Diameter.IntervalScoresE
public import Diameter.IntervalScoresF
public import Diameter.IntervalScoresG
public import Diameter.IntervalScoresH
public import Diameter.IntervalScoresI
import Diameter.BuildGroup0378

@[expose] public section

namespace Erdos1045.GridModel

variable {m : ℕ}

/-- Uniform finite comparison of the canonical sign energy with a rational product witness. -/
theorem target_gap (hl : 8 ≤ m) (hu : m ≤ 63) :
    ((2*m : ℕ) : ℝ)^2 * (Box.score (Word.canonical m) - (GridTrial.target (2*m) : ℝ)) <
      0.299369 := by
  interval_cases m
  · exact gap8
  · exact gap9
  · exact gap10
  · exact gap11
  · exact gap12
  · exact gap13
  · exact gap14
  · exact gap15
  · exact gap16
  · exact gap17
  · exact gap18
  · exact gap19
  · exact gap20
  · exact gap21
  · exact gap22
  · exact gap23
  · exact gap24
  · exact gap25
  · exact gap26
  · exact gap27
  · exact gap28
  · exact gap29
  · exact gap30
  · exact gap31
  · exact gap32
  · exact gap33
  · exact gap34
  · exact gap35
  · exact gap36
  · exact gap37
  · exact gap38
  · exact gap39
  · exact gap40
  · exact gap41
  · exact gap42
  · exact gap43
  · exact gap44
  · exact gap45
  · exact gap46
  · exact gap47
  · exact gap48
  · exact gap49
  · exact gap50
  · exact gap51
  · exact gap52
  · exact gap53
  · exact gap54
  · exact gap55
  · exact gap56
  · exact gap57
  · exact gap58
  · exact gap59
  · exact gap60
  · exact gap61
  · exact gap62
  · exact gap63

theorem max_gap (hl : 8 ≤ m) (hu : m ≤ 63) :
    ((2*m : ℕ) : ℝ)^2 *
      (Box.score (Word.canonical m) - Real.log (M (2*m) / ((2*m : ℕ) : ℝ)^(2*m))) <
      0.299369 := by
  have ht := GridTrial.log_lt (n := 2*m) (even_two_mul m) (by omega) (by omega)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub_left ht.le _) (sq_nonneg _))
    (target_gap hl hu)

theorem lower_bound (hl : 8 ≤ m) (hu : m ≤ 63) :
    Box.score (Word.canonical m) - 0.299369 / ((2*m : ℕ) : ℝ)^2 <
      Real.log (M (2*m) / ((2*m : ℕ) : ℝ)^(2*m)) := by
  have hp : 0 < ((2*m : ℕ) : ℝ)^2 := by positivity
  rw [sub_lt_comm, lt_div_iff₀ hp, mul_comm]
  exact max_gap hl hu

theorem optimal_bound {z : Fin (2*m) → ℂ} (hz : Optimal z) (hl : 8 ≤ m) (hu : m ≤ 63) :
    Box.score (Word.canonical m) - 0.299369 / ((2*m : ℕ) : ℝ)^2 <
      Real.log (Δ z / ((2*m : ℕ) : ℝ)^(2*m)) := by
  rw [hz.2]
  exact lower_bound hl hu

theorem secant_bound {z : Fin (2*m) → ℂ} (hz : Optimal z) (hl : 8 ≤ m) (hu : m ≤ 63) :
    Box.score (Word.canonical m) - 0.56 / ((2*m : ℕ) : ℝ)^2 <
      Real.log (Δ z / ((2*m : ℕ) : ℝ)^(2*m)) := by
  exact lt_of_le_of_lt (sub_le_sub_left
    (div_le_div_of_nonneg_right (by norm_num : (0.299369 : ℝ) ≤ 0.56) (sq_nonneg _)) _)
    (optimal_bound hz hl hu)

end Erdos1045.GridModel
