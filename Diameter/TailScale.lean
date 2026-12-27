module

public import Diameter.Defs
public import Diameter.BoxModel
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
import Diameter.BuildAfterFrozenHarmonic

/-!
# Uniform scale estimates for orders at least 10000
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Tail

open Real

variable {x : ℝ} {n : ℕ}

/-- A single tangent to the logarithm at 8192 suffices on the entire ray. -/
theorem log_ray (hx : 10000 ≤ x) : 1 + log x ≤ 0.001024 * x := by
  have hx₀ : 0 < x := by linarith
  have ht := log_le_sub_one_of_pos (show 0 < x / 2 ^ 13 by positivity)
  rw [log_div hx₀.ne' (by positivity), log_pow] at ht
  norm_num at ht
  linarith only [hx, ht, log_two_lt_d9]

theorem sqrt_log_bound (hx : 10000 ≤ x) : √(1 + log x) ≤ 0.032 * √x := by
  have hx₀ : 0 ≤ x := by linarith
  have hlog := log_nonneg (show 1 ≤ x by linarith)
  have hb : (√(1 + log x)) ^ 2 ≤ (0.032 * √x) ^ 2 := by
    rw [sq_sqrt (by positivity), mul_pow, sq_sqrt hx₀]
    linarith only [log_ray hx]
  exact le_of_sq_le_sq hb (by positivity)

theorem inv_order_bound (hx : 10000 ≤ x) : x⁻¹ ≤ 0.0001 := by
  rw [inv_eq_one_div, div_le_iff₀ (by linarith : 0 < x)]
  linarith

theorem inv_root_bound (hx : 10000 ≤ x) : (√x)⁻¹ ≤ 0.01 := by
  have hx₀ : 0 < x := by linarith
  have hroot : 100 ≤ √x := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt hx₀.le]
    linarith
  rw [inv_eq_one_div, div_le_iff₀ (by positivity : 0 < √x)]
  linarith

theorem scaled_log_bound (hx : 10000 ≤ x) : √(1 + log x) * (√x)⁻¹ ≤ 0.032 := by
  have hx₀ : 0 < x := by linarith
  rw [← div_eq_mul_inv, div_le_iff₀ (sqrt_pos.mpr hx₀)]
  exact sqrt_log_bound hx

theorem amplitude_bounds_128 (hn : 128 ≤ n) :
    π / 2 ≤ Box.amplitude n ∧ Box.amplitude n ≤ 1.571 := by
  have hn' : (128 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  let t := π / (2 * (n : ℝ))
  have ht₀ : 0 < t := by unfold t; positivity
  have ht₁ : t ≤ 0.013 := by
    unfold t
    rw [div_le_iff₀ (by positivity)]
    linarith only [hn', pi_lt_d4]
  have ht : t < π / 2 := by linarith only [ht₁, pi_gt_d2]
  have hid : (n : ℝ) * t = π / 2 := by
    unfold t
    field_simp
  change π / 2 ≤ (n : ℝ) * tan t ∧ (n : ℝ) * tan t ≤ 1.571
  constructor
  · exact hid.ge.trans (mul_le_mul_of_nonneg_left (le_tan ht₀.le ht) hn₀.le)
  · have hc : 0.9999 ≤ cos t := by
      linarith only [pow_le_pow_left₀ ht₀.le ht₁ 2, one_sub_sq_div_two_le_cos (x := t)]
    rw [tan_eq_sin_div_cos, ← mul_div_assoc,
      div_le_iff₀ (by linarith only [hc] : 0 < cos t)]
    linarith only [hid, mul_le_mul_of_nonneg_left (sin_le ht₀.le) hn₀.le, hc, pi_lt_d4]

theorem amplitude_bounds (hn : 10000 ≤ n) :
    π / 2 ≤ Box.amplitude n ∧ Box.amplitude n ≤ 1.571 :=
  amplitude_bounds_128 (by omega)

theorem amplitude_pi_ratio (hn : 10000 ≤ n) : π / Box.amplitude n ≤ 2 := by
  rw [div_le_iff₀ (Box.amplitude_pos (by omega : 2 ≤ n))]
  linarith only [(amplitude_bounds hn).1]

end Erdos1045.Tail
