module

public import Diameter.PerimeterRegions
public import Diameter.AlgebraActive

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Green.Support

open Real Set MeasureTheory

variable {u t q : ℝ}

private theorem first_bound : node 0.032 ≤ 0.051 := by
  rw [node_first]
  linarith [pi_lt_d4]

private theorem first_le : node 0.032 ≤ π/2 := node_le (by norm_num)

private theorem le_first (ht : t ≤ π/128) : t ≤ node 0.032 := by
  rw [node_first]
  linarith [pi_pos]

private theorem first_area (hu : |u| ≤ 1) (ht : 0 < t) (ht' : t ≤ π/128) :
    area u t (node 0.032) = A u t - A u (node 0.032) := by
  have ht₁ := le_first ht'
  unfold area
  have he : EqOn (fun x => |H u x|) (fun x => -H u x) (uIcc t (node 0.032)) := by
    rw [uIcc_of_le ht₁]
    intro x hx
    apply abs_of_nonpos
    have hh : u * sin (3*x) ≤ |sin (3*x)| := by
      apply le_trans (le_abs_self _)
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hu
    exact (add_le_add le_rfl hh).trans (inactive_small (ht.trans_le hx.1)
      (hx.2.trans first_bound))
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_neg, A_sub u ht ht₁ first_le]
  ring

theorem area_le (hu : |u| ≤ 1) (ht : 0 < t) (ht' : t ≤ π/128)
    (hmain : area u (node 0.032) (π/2) ≤ A u (node 0.032) - (π/2 - u/3) + q) :
    area u t (π/2) ≤ A u t - (π/2 - u/3) + q := by
  rw [← area_add u ht (le_first ht') first_le le_rfl, first_area hu ht ht']
  linarith only [hmain]

private theorem log_bound : log (0.0491) ≤ -3.01 := by
  have hh := ((QI.holds_point 0.0491).log 9 (by decide +kernel)).2
  have hl : ((QI.point 0.0491).log 9).hi ≤ -3.01 := by decide +kernel
  have he := hh.trans (Rat.cast_le.mpr hl)
  simpa only [Rat.cast_neg, Rat.cast_ofScientific] using he

/-- The lower endpoint removes at least twice its width in the symmetric primitive. -/
theorem primitive_start (ht : 0 < t) (ht' : t ≤ π/128) :
    A 0 t - π/2 ≤ -2*t := by
  have ht₀ : t ≤ 0.025 := by linarith [pi_lt_d4]
  have ht₁ : t ≤ π/2 := by linarith
  have hs := green_sin_pos ht ht₁
  have hl : log (2*sin t) ≤ -3.01 :=
    (Real.log_le_log (by positivity) (by linarith [pi_lt_d4, Real.sin_le ht.le] :
      2*sin t ≤ 0.0491)).trans log_bound
  have hs' : 0.999*t ≤ sin t := by
    have he := pow_le_pow_left₀ ht.le ht₀ 2
    linarith only [sin_ge_sub_cube ht.le, mul_le_mul_of_nonneg_left he ht.le, ht]
  unfold A
  linarith only [hs', ht, mul_le_mul_of_nonneg_left hl hs.le,
    mul_le_mul_of_nonneg_left (cos_le_one t) (sub_nonneg.mpr ht₁),
    Real.sin_le (by positivity : 0 ≤ 3*t)]

private theorem abs_mean (a b : ℝ) : max |a| |b| = (|a+b| + |a-b|)/2 := by
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem W_one (x : ℝ) : W 1 x = (|H 1 x| + |H (-1) x|)/2 := by
  simpa only [W, H, one_mul, neg_one_mul, sub_eq_add_neg] using abs_mean (P x) (sin (3*x))

theorem integral_W_zero (ht : 0 < t) (ht' : t ≤ π/128) :
    (∫ x in t..(π/2), W 0 x) ≤ 0.742 - 2*t := by
  have he : W 0 = fun x => |H 0 x| := by
    funext x
    simp [W, H]
  rw [he]
  change area 0 t (π/2) ≤ _
  linarith only [area_le (by norm_num) ht ht' main_zero, primitive_start ht ht']

theorem integral_W_one (ht : 0 < t) (ht' : t ≤ π/128) :
    (∫ x in t..(π/2), W 1 x) ≤ 1.2073 - 2*t := by
  have ht₁ : t ≤ π/2 := by linarith
  simp_rw [W_one]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    (H_int 1 ht ht₁ le_rfl).abs (H_int (-1) ht ht₁ le_rfl).abs]
  change (area 1 t (π/2) + area (-1) t (π/2))/2 ≤ _
  have he : A 1 t + A (-1) t = 2 * A 0 t := by unfold A; ring
  linarith only [area_le (by norm_num) ht ht' main_plus,
    area_le (by norm_num) ht ht' main_minus, he, primitive_start ht ht']

end Erdos1045.Box.Green.Support
