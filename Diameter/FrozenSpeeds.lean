module

public import Diameter.Defs
public import Diameter.FrozenSlot
import Diameter.BuildAfterBoxError

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Real

/-- The two uniform scale bounds used to differentiate the contact equation. -/
structure Rates (n e : ℝ) : Prop where
  big : 128 ≤ n
  lower : 6.28 ≤ n ^ 2 * e
  upper : n ^ 2 * e ≤ 6.284

theorem rates {n : ℕ} (hn : 128 ≤ n) : Rates n (eps n) :=
  ⟨by exact_mod_cast hn, (eps_bounds hn).1, (eps_bounds hn).2⟩

namespace Rates

variable {n e : ℝ} (a : Rates n e)
include a

theorem pos : 0 < n := by linarith only [a.big]

theorem ep : 0 < e :=
  pos_of_mul_pos_right (by linarith only [a.lower] : 0 < n ^ 2 * e) (sq_nonneg _)

theorem root : 11.31 ≤ √n := by
  exact (le_sqrt (by norm_num) a.pos.le).mpr (by linarith only [a.big])

theorem kroot : kappa n ≤ 0.0884 * √n := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt a.pos.le]
  linarith only [kappa_order a.big, a.pos]

theorem root_scale : 6.28 * 11.31 ≤ e * (n ^ 2 * √n) := by
  rw [← mul_assoc, mul_comm e]
  exact mul_le_mul a.lower a.root (by norm_num) (by linarith only [a.lower])

theorem order_scale : 6.28 * 128 ≤ e * n ^ 3 := by
  rw [pow_succ, ← mul_assoc, mul_comm e]
  exact mul_le_mul a.lower a.big (by norm_num) (by linarith only [a.lower])

theorem turn : 1.00002 / e * (18.51 / (n ^ 2 * √n)) ≤ 0.261 := by
  have hn := a.pos
  have he := a.ep
  rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
  linarith only [a.root_scale]

theorem midpoint : 38 / 6.28 * (1.01 / n) ≤ 0.048 := by
  rw [div_mul_div_comm, div_le_iff₀ (mul_pos (by norm_num) a.pos)]
  linarith only [a.big]

theorem feedback : 54 * kappa n / n ^ 2 ≤ 0.0033 := by
  rw [div_le_iff₀ (pow_pos a.pos _)]
  linarith only [kappa_scale a.big, mul_le_mul_of_nonneg_right a.big a.pos.le, a.pos]

theorem drift : 54 * kappa n / n ^ 2 * (0.923 * √n) ≤ 0.0345 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos a.pos _)]
  have h := mul_le_mul_of_nonneg_right a.kroot (sqrt_nonneg n)
  rw [mul_assoc, ← sq, sq_sqrt a.pos.le] at h
  linarith only [h, mul_le_mul_of_nonneg_right a.big a.pos.le, a.pos]

theorem p_rms : 0.35 + 0.923 * √n * 1 ≤ 0.955 * √n := by linarith only [a.root]

theorem p_sup : 1.415 * 0.35 + 0.653 * n * 1 ≤ 0.658 * n := by linarith only [a.big]

theorem accel : 1.00002 / e * (4 * 5.657 / (2 * n ^ 2 * √n)) ≤ 0.160 := by
  have hn := a.pos
  have he := a.ep
  rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
  linarith only [a.root_scale]

theorem accel_mean : 1.00002 / e * (32 / (2 * n ^ 3)) ≤ 0.020 := by
  have hn := a.pos
  have he := a.ep
  rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
  linarith only [a.order_scale]

theorem mixed : 2.02 * (4.3 * kappa n / n * (0.955 * √n)) ≤ 0.734 := by
  rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ a.pos]
  have h := mul_le_mul_of_nonneg_right a.kroot (sqrt_nonneg n)
  rw [mul_assoc, ← sq, sq_sqrt a.pos.le] at h
  linarith only [h, a.pos]

theorem mixed_mean : 2.02 * (1.01 / n * (0.955 * √n)) ≤ 0.173 := by
  rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ a.pos]
  have h := mul_le_mul_of_nonneg_right a.root (sqrt_nonneg n)
  rw [← sq, sq_sqrt a.pos.le] at h
  linarith only [h, a.pos]

theorem radial : 0.501 * e * (0.658 * n * (0.955 * √n)) ≤ 0.176 := by
  apply le_of_mul_le_mul_right _ (sqrt_pos_of_pos a.pos)
  rw [mul_assoc, mul_assoc (0.658 * n), mul_assoc (0.955 : ℝ), ← sq, sq_sqrt a.pos.le]
  linarith only [a.upper, a.root]

theorem radial_mean : 0.501 * e * (0.955 * √n) ^ 2 ≤ 0.023 := by
  rw [mul_pow, sq_sqrt a.pos.le]
  apply le_of_mul_le_mul_right _ a.pos
  linarith only [a.upper, a.big]

theorem tiny_turn : 18.51 / (n ^ 2 * √n) ≤ 0.0001 := by
  have hn := a.pos
  rw [div_le_iff₀ (by positivity)]
  have h : 128 ^ 2 * 11.31 ≤ n ^ 2 * √n :=
    mul_le_mul (pow_le_pow_left₀ (by norm_num) a.big 2) a.root (by norm_num) (sq_nonneg _)
  linarith only [h]

theorem tiny_angle : 1.01 / n ≤ 0.0079 := by
  rw [div_le_iff₀ a.pos]
  linarith only [a.big]

theorem tiny_peak : 4.3 * kappa n / n ≤ 0.0336 := by
  rw [div_le_iff₀ a.pos]
  linarith only [kappa_scale a.big, a.pos]

theorem tiny_free : e * (0.955 * √n) ≤ 0.00415 := by
  apply le_of_mul_le_mul_right _ (mul_pos a.pos (sqrt_pos_of_pos a.pos))
  have h := mul_le_mul a.big a.root (by norm_num) a.pos.le
  rw [show e * (0.955 * √n) * (n * √n) = 0.955 * (n ^ 2 * e) by
    rw [mul_mul_mul_comm, mul_assoc (0.955 : ℝ), ← sq, sq_sqrt a.pos.le]
    ring]
  linarith only [a.upper, h]

end Rates

end Erdos1045.Frozen
