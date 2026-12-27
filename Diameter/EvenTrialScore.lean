module

public import Diameter.Defs
public import Diameter.EvenTrialPower
public import Diameter.TailMultiplier

/-!
# A strict margin above the uniform balanced score

At the lowest order keep the quadratic correction in the third mode.
At every larger order the seven-mode lower estimate suffices as it stands.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.EvenTrial

open Finset Spectral

private theorem third_at_128 :
    0.24230 ≤ Box.gamma 128 3 * Box.power (Box.field (Word.canonical 64)) 3 := by
  have hu := Box.u_trial_bound (by decide : 3 ≤ 3) (by decide : 13 * 3 ≤ 4 * 128)
  have hp := u_pos (by decide : 0 < 3) (by decide : 3 < 128)
  have hsq := pow_le_pow_left₀ hp.le hu 2
  have hg : 0.24245 ≤ Box.gamma 128 3 := by
    rw [Tail.gamma_active (by decide : Box.active 128 3)]
    refine le_trans ?_ (Box.gamma_trial (by decide : 3 ≤ 3) (by decide : 3 + 3 ≤ 128))
    rw [le_div_iff₀ (pow_pos hp 2)]
    norm_num at hsq ⊢
    linarith only [hsq]
  have hf : 0.99944 ≤ Box.power (Box.field (Word.canonical 64)) 3 := by
    have hb := Box.bracket_lower (by decide : 3 ≤ 64) (by decide : Odd 1)
    refine le_trans ?_ (Box.power_trial (by decide : 3 ≤ 64) (by decide : Odd 3) (by decide))
    rw [le_div_iff₀ (pow_pos hp 2)]
    norm_num at hsq hb ⊢
    linarith only [hsq, hb]
  exact le_trans (by norm_num) (mul_le_mul hg hf (by norm_num) (Box.gamma_nonneg _ _))

private theorem score_at_128 : 0.25607 < Box.score (Word.canonical 64) := by
  have h := Box.V_subsum (m := 64) (k := 7) (by decide) (by decide)
    (Box.field (Word.canonical 64))
  have hb (j : ℕ) (hj : Odd j) (hu : j ≤ 13) :=
    Box.trial_mode (by decide : 3 ≤ 64) hj (by omega)
  have h₁ := third_at_128
  have h₃ := hb 3 (by decide) (by decide)
  have h₅ := hb 5 (by decide) (by decide)
  have h₇ := hb 7 (by decide) (by decide)
  have h₉ := hb 9 (by decide) (by decide)
  have h₁₁ := hb 11 (by decide) (by decide)
  have h₁₃ := hb 13 (by decide) (by decide)
  refine lt_of_lt_of_le ?_ h
  norm_num [sum_range_succ] at h₃ h₅ h₇ h₉ h₁₁ h₁₃ ⊢
  linarith only [h₁, h₃, h₅, h₇, h₉, h₁₁, h₁₃]

variable {m : ℕ}

/-- A margin large enough to pay the trial loss uniformly. -/
theorem score_lower (hn : 128 ≤ 2 * m) : 0.25607 < Box.score (Word.canonical m) := by
  by_cases hm : m = 64
  · subst m
    exact score_at_128
  have h := Box.trial_sum (k := 7) (m := m) (by omega) (by omega)
  have hN : (130 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (show 130 ≤ 2 * m by omega)
  have h₁ := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 130) hN
  refine lt_of_lt_of_le ?_ h
  norm_num [sum_range_succ] at h₁ ⊢
  linarith only [h₁]

theorem score_gt (hn : 128 ≤ 2 * m) : 0.256 < Box.score (Word.canonical m) :=
  Box.trial_lower (by omega)

end Erdos1045.EvenTrial
