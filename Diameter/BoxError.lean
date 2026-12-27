module

public import Diameter.Defs
public import Diameter.BoxErrorSum

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Green

open Real Finset

variable {m j : ℕ}

theorem green_b_bound (hm : 64 ≤ m) : 0 < b m ∧ b m ≤ 0.0491 := by
  have hr : (64 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0 : ℝ) < m := by linarith
  exact ⟨div_pos pi_pos hp, (div_le_iff₀ hp).mpr (by linarith [pi_lt_d4])⟩

theorem green_normalize (hm : 64 ≤ m) :
    1 / ((2 * m : ℕ) : ℝ) = b m * (1 / (2 * π)) := by
  have hp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  unfold b
  push_cast
  field_simp

theorem green_err_le (hm : 64 ≤ m) (he : Bounds m) (hj : j ∈ Icc 1 (h m)) :
    |err m j| ≤ (1 / ((2 * m : ℕ) : ℝ) + 0.126 * b m ^ 2) * cos (b m * j) +
      7 / 108 * (1 / (j : ℝ) ^ 2) := by
  have hm₀ : 0 < m := by omega
  have ht₀ := green_site_pos hm₀ (mem_Icc.mp hj).1
  have ht₁ := green_site_lt hm₀ (mem_Icc.mp hj).2
  have hc := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], ht₁⟩
  obtain ⟨hb, hb'⟩ := green_b_bound hm
  obtain ⟨hl, hu⟩ := he j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
  have hc₁ := cos_le_one (b m * j)
  have hcot : b m ^ 2 * cot (b m * j) ^ 2 * cos (b m * j) ≤ 1 / (j : ℝ) ^ 2 :=
    (mul_le_of_le_one_right (by positivity) hc₁).trans (green_cot_sq hm₀ hj)
  have hdiag : 3 * b m ^ 2 / 16 ≤ 1 / ((2 * m : ℕ) : ℝ) := by
    rw [green_normalize hm]
    have ht : 1 / 8 ≤ 1 / (2 * π) := one_div_le_one_div_of_le
      (by positivity) (by linarith [pi_lt_four])
    linarith only [mul_le_mul_of_nonneg_left ht hb.le, mul_le_mul_of_nonneg_left hb' hb.le, hb]
  apply abs_le.mpr
  constructor
  · have hn : 0 ≤ (1 / ((2 * m : ℕ) : ℝ) + 0.126 * b m ^ 2) * cos (b m * j) := by
      positivity
    linarith only [hl, hcot, mul_le_mul_of_nonneg_right hdiag hc.le, hn]
  · linarith only [hu, hcot, show 0 ≤ 1 / (j : ℝ) ^ 2 by positivity]

theorem green_error_sum (hm : 64 ≤ m) (he : Bounds m) :
    2 * ∑ j ∈ Icc 1 (h m), |err m j| ≤ 0.547 := by
  have hc := green_sum_cos (show 2 ≤ m by omega)
  obtain ⟨hb, hb'⟩ := green_b_bound hm
  have hp : 1 / (2 * π) ≤ 0.15916 := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * π)]
    linarith [pi_gt_d4]
  have ha : (1 / ((2 * m : ℕ) : ℝ) + 0.126 * b m ^ 2) *
      (∑ j ∈ Icc 1 (h m), cos (b m * j)) ≤ 0.15916 + 0.126 * 0.0491 := by
    rw [green_normalize hm, show b m * (1 / (2 * π)) + 0.126 * b m ^ 2 =
      (1 / (2 * π) + 0.126 * b m) * b m by ring, mul_assoc]
    exact (mul_le_of_le_one_right (by positivity) hc).trans (by linarith)
  have ht := sum_le_sum (s := Icc 1 (h m)) (fun j hj => green_err_le hm he hj)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at ht
  have hr := sum_squares_reciprocal (show 5 ≤ h m by unfold h; omega)
  linarith only [ht, ha, hr]

theorem green_quarter_err (hm : 0 < m) (hp : Even m) : err m (m / 2) = 0 := by
  have h₀ : b m * (↑(m / 2) : ℝ) = π / 2 := by
    rw [← b_mul_m hm]
    have he : ((m : ℝ)) = 2 * (↑(m / 2) : ℝ) := by
      rw [Nat.even_iff] at hp
      exact_mod_cast (show m = 2 * (m / 2) by omega)
    linarith only [congrArg (b m * ·) he]
  rw [err, quarter_kernel hm hp, zero_div, h₀, K, cos_pi_div_two]
  ring

theorem green_error_starred (hm : 64 ≤ m) (he : Bounds m) :
    2 * starred m (fun j => |err m j|) ≤ 0.547 := by
  simp only [starred]
  split
  next hp =>
    rw [green_quarter_err (by omega) hp, abs_zero, zero_div, add_zero]
    exact green_error_sum hm he
  next =>
    rw [add_zero]
    exact green_error_sum hm he

end Erdos1045.Box.Green
