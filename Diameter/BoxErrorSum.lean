module

public import Diameter.Defs
public import Diameter.BoxResponse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
import Diameter.BuildAfterConeDualStep

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Green

open Real Finset

variable {m j : ℕ}

theorem sum_squares_reciprocal {k : ℕ} (hk : 5 ≤ k) :
    ∑ j ∈ Icc 1 k, 1 / (j : ℝ) ^ 2 ≤ 5 / 3 := by
  suffices (∑ j ∈ Icc 1 k, 1 / (j : ℝ) ^ 2) + 1 / (k : ℝ) ≤ 5 / 3 by
    linarith [show 0 ≤ (1 : ℝ) / k by positivity]
  induction k, hk using Nat.le_induction with
  | base =>
    rw [sum_Icc_succ_top (by decide : 1 ≤ 4 + 1),
        sum_Icc_succ_top (by decide : 1 ≤ 3 + 1),
        sum_Icc_succ_top (by decide : 1 ≤ 2 + 1),
        sum_Icc_succ_top (by decide : 1 ≤ 1 + 1)]
    norm_num
  | succ k hk ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have ht : 1 / ((k : ℝ) + 1) ^ 2 + 1 / ((k : ℝ) + 1) ≤ 1 / (k : ℝ) := by
      field_simp
      nlinarith
    push_cast
    linarith

theorem green_step_cos (hm : 2 ≤ m) (hj : j + 1 ≤ h m) :
    b m * cos (b m * ((j + 1 : ℕ) : ℝ)) ≤
      sin (b m * ((j + 1 : ℕ) : ℝ)) - sin (b m * j) := by
  let y := b m * j + a m
  have ha := green_a_range hm
  have hy₀ : 0 ≤ y := by
    dsimp only [y, b]
    exact add_nonneg (by positivity) ha.1.le
  have he : b m * ((j + 1 : ℕ) : ℝ) = y + a m := by
    dsimp only [y]
    push_cast
    linarith [b_eq m]
  have hy : y < π / 2 := by
    have ht := green_site_lt (by omega) hj
    rw [he] at ht
    linarith [ha.1]
  have hyc := cos_pos_of_mem_Ioo (x := y) ⟨by linarith [pi_pos], hy⟩
  have hac := cos_pos_of_mem_Ioo ⟨by linarith [ha.1, pi_pos], ha.2⟩
  have hs := le_tan ha.1.le ha.2
  rw [tan_eq_sin_div_cos, le_div_iff₀ hac] at hs
  have h₁ : cos (y + a m) ≤ cos y * cos (a m) := by
    rw [cos_add]
    exact sub_le_self _ (mul_nonneg
      (sin_nonneg_of_nonneg_of_le_pi hy₀ (by linarith [pi_pos]))
      (sin_nonneg_of_nonneg_of_le_pi ha.1.le (by linarith [ha.2, pi_pos])))
  have h₂ : b m * j = y - a m := by dsimp only [y]; ring
  rw [he, h₂, sin_add, sin_sub]
  calc
    _ ≤ b m * (cos y * cos (a m)) :=
      mul_le_mul_of_nonneg_left h₁ (by unfold b; positivity)
    _ = 2 * cos y * (a m * cos (a m)) := by rw [b_eq]; ring
    _ ≤ 2 * cos y * sin (a m) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

theorem green_sum_cos (hm : 2 ≤ m) :
    b m * ∑ j ∈ Icc 1 (h m), cos (b m * j) ≤ 1 := by
  have hc : ∀ k : ℕ, k ≤ h m →
      b m * ∑ j ∈ Icc 1 k, cos (b m * j) ≤ sin (b m * k) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ k + 1), mul_add]
      linarith only [ih (by omega), green_step_cos hm hk]
  exact (hc _ le_rfl).trans (sin_le_one _)

theorem green_cot_sq (hm : 0 < m) (hj : j ∈ Icc 1 (h m)) :
    b m ^ 2 * cot (b m * j) ^ 2 ≤ 1 / (j : ℝ) ^ 2 := by
  have ht := green_site_lt hm (mem_Icc.mp hj).2
  have hp := green_site_pos hm (mem_Icc.mp hj).1
  have hc := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], ht⟩
  have hs := response_sin_pos hm hj
  have ha := le_tan hp.le ht
  rw [tan_eq_sin_div_cos, le_div_iff₀ hc] at ha
  have hj₀ : (0 : ℝ) < j := by exact_mod_cast (show 0 < j from (mem_Icc.mp hj).1)
  have hu : b m * cot (b m * j) ≤ 1 / (j : ℝ) := by
    rw [cot_eq_cos_div_sin]
    field_simp
    linarith only [ha]
  have hl : 0 ≤ b m * cot (b m * j) := by
    rw [cot_eq_cos_div_sin]
    exact mul_nonneg (by unfold b; positivity) (by positivity)
  simpa only [mul_pow, div_pow, one_pow] using pow_le_pow_left₀ hl hu 2

end Erdos1045.Box.Green
