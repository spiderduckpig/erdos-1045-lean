module

public import Diameter.ConeEntropy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.LinearCombination
import Diameter.BuildAfterSmallFourBound

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Real

variable {r β τ R W h z : ℝ}

/-- Algebraic sufficient conditions for a sector price. -/
structure Sector (τ R W h : ℝ) : Prop where
  entropy : 2 * 0.455 * (1 + 2 * R) ≤ 3 * (2 - τ)
  reserve : 0 < 1 - τ / 2 - 0.455
  linear : 2 * (1.455 - W) ≤ 1.6 * (2 - h)
  height : h ≤ 2
  quadratic : h * (2 * (1.455 - W))^2 ≤
    4 * (1 - τ / 2 - 0.455) * (1.6 * (2 - h) - 2 * (1.455 - W))

private theorem sector_square {δ A B : ℝ} (hδ : 0 < δ) (hz : 0 ≤ z)
    (hd : z * B ^ 2 ≤ 4 * δ * (A - B)) (r : ℝ) :
    0 ≤ δ * (r - 1) ^ 2 + r * z * (A * r - B) := by
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4 * δ by positivity)
  have hd' := mul_le_mul_of_nonneg_right hd (mul_nonneg hz (sq_nonneg r))
  nlinarith only [hd', sq_nonneg (2 * δ * (r - 1) + B * r * z)]

theorem Sector.scalar (hs : Sector τ R W h) (hr : 0 < r) (hr' : r ≤ R)
    (hz : 0 ≤ z) (hz' : z ≤ h) :
    0 ≤ (2 - τ) * phi r - 0.455 * (r - 1)^2 +
        r * z * (1.6 * (2 - z) * r - 2 * (1.455 - W)) := by
  have hc := mul_le_mul_of_nonneg_right hz' (mul_nonneg hr.le (mul_nonneg hr.le hz))
  suffices hs' : 0 ≤ (2 - τ) * phi r - 0.455 * (r - 1)^2 +
      r * z * (1.6 * (2 - h) * r - 2 * (1.455 - W)) by linarith only [hs', hc]
  rcases le_total r 1 with hu | hu
  · have hx : 0 ≤ 2 - τ := by linarith [hs.reserve]
    have hv : (r - 1)^2 ≤ 2 * phi r := by
      linarith only [sq_deviation_le hr hu]
    have hq := (mul_le_mul_of_nonneg_right hz' (sq_nonneg (2 * (1.455 - W)))).trans
      hs.quadratic
    have hs' := sector_square hs.reserve hz hq r
    linarith only [hs', mul_le_mul_of_nonneg_left hv hx]
  · have h₁ : 0 ≤ (2 - τ) * phi r - 0.455 * (r - 1)^2 := by
      linarith only [sq_deviation_le hr hr', mul_le_mul_of_nonneg_right hs.entropy (phi_nonneg hr)]
    have h₂ : 0 ≤ 1.6 * (2 - h) * r - 2 * (1.455 - W) := by
      nlinarith only [hs.linear, mul_nonneg (sub_nonneg.mpr hs.height) (sub_nonneg.mpr hu)]
    exact add_nonneg h₁ (mul_nonneg (mul_nonneg hr.le hz) h₂)

/-- Pointwise estimate to sum over a layer of chords. -/
theorem Sector.estimate (hs : Sector τ R W h) (hr : 0 < r) (hr' : r ≤ R)
    (hb : 1 - cos β ≤ h) :
    2 * (r * (1 - cos β)) - 2 * phi r ≤
    1.145 * (r * sin β)^2 - 0.455 * (r * cos β - 1)^2 +
      2 * W * (r * (1 - cos β)) - τ * phi r := by
  have he := hs.scalar hr hr' (sub_nonneg.mpr (cos_le_one β)) hb
  linear_combination he - 1.145 * r^2 * sin_sq_add_cos_sq β

def height (b : ℝ) : ℝ := b^2 / 2 - b^4 / 32

theorem height_bound {b : ℝ} (hb : |β| ≤ b) (hb' : b ≤ 1) : 1 - cos β ≤ height b := by
  have h0 := (abs_nonneg β).trans hb
  have hbπ : b ≤ π := by linarith [pi_gt_three]
  have h₁ := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg β) hbπ hb
  rw [cos_abs] at h₁
  have h₂ := one_sub_sq_div_two_le_cos (x := b / 2)
  have h₃ : 0 ≤ 1 - (b / 2)^2 / 2 := by
    nlinarith only [(sq_le_sq₀ h0 zero_le_one).mpr hb']
  have h₄ := pow_le_pow_left₀ h₃ h₂ 2
  have h₅ : cos b = 2 * cos (b / 2)^2 - 1 := by
    simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using cos_two_mul (b / 2)
  unfold height
  nlinarith only [h₁, h₄, h₅]

/-- Angle and price table. The second rough layer requires no angle bound. -/
inductive Row : ℝ → ℝ → ℝ → ℝ → Prop
  | rough3 : Row 0.25 2.26 0.47 0.80
  | rough4 : Row 0.25 2.26 0.24 0.55
  | rough5 : Row 0.25 2.26 0.16 0.46
  | rough6 : Row 0.25 2.26 0.10 0.40
  | rough7 : Row 0.25 2.26 0.08 0.375
  | rough8 : Row 0.25 2.26 0.05 0.35
  | rough9 : Row 0.25 2.26 0.03 0.33
  | rough13 : Row 0.25 2.26 0 0.28
  | fine2 : Row 0.60 1.80 0.21 0.41
  | fine3 : Row 0.60 1.80 0.07 0.30
  | fine4 : Row 0.60 1.80 0.03 0.26
  | fine5 : Row 0.60 1.80 0 0.23

theorem Row.sector {b : ℝ} (hw : Row τ R W b) : Sector τ R W (height b) := by
  cases hw <;> constructor <;> norm_num [height]

theorem Row.estimate {b : ℝ} (hw : Row τ R W b) (hr : 0 < r) (hr' : r ≤ R)
    (hb : |β| ≤ b) :
    2 * (r * (1 - cos β)) - 2 * phi r ≤
    1.145 * (r * sin β)^2 - 0.455 * (r * cos β - 1)^2 +
      2 * W * (r * (1 - cos β)) - τ * phi r :=
  hw.sector.estimate hr hr' (height_bound hb (by cases hw <;> norm_num))

theorem rough_second_sector : Sector 0.25 2.26 1.455 2 := by
  constructor <;> norm_num

end Erdos1045.Cone
