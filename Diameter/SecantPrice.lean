module

public import Diameter.Defs
public import Diameter.SecantCaps
public import Mathlib.Tactic.LinearCombination
import Diameter.BuildAfterMatrixReuseCheck

/-!
# Squared tests for the secant prices

The regular chord and the test chord may be multiplied by the same
positive scale. Clearing both lengths avoids taking a square root for
each comparison.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Secant.Price

open Real

def dot (d w : ℂ) : ℝ := d.re * w.re + d.im * w.im

def area (d w : ℂ) : ℝ := d.im * w.re - d.re * w.im

variable {d w : ℂ} {b s c p q l k r h : ℝ}

theorem relative_height (hd : d ≠ 0) (hw : w ≠ 0) (b : ℝ) :
    (1 - height (d / w) b) * (‖d‖ * ‖w‖) =
      cos b * dot d w - sin b * |area d w| := by
  have hd' := norm_pos_iff.mpr hd
  have hw' := norm_pos_iff.mpr hw
  rw [height, sub_sub_cancel, Complex.div_re, Complex.div_im, ← add_div, ← sub_div,
    abs_div, Complex.normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖w‖), norm_div]
  unfold dot area
  field_simp

/-- The discriminant test after clearing the price denominator. -/
theorem disc (hq : 0 < q) (he : h * ((q + l) ^ 2 + (q - l) * (k + l)) ≤
    2 * (q - l) * (k - q)) :
    h * (1 + l / q) ^ 2 ≤ (1 - l / q) *
      ((k / q + l / q) * (2 - h) - 2 * (1 + l / q)) := by
  field_simp
  linarith only [he]

/-- The two squared tests. The positive scales `p` and `q` are respectively
the denominator for the radial and trigonometric bounds and that of the
quadratic coefficients. -/
theorem squared (hb : b < π / 2) (hp : 0 < p) (hq : 0 < q)
    (hc : c ≤ p * cos b) (hs : p * sin b ≤ s)
    (hl : 0 ≤ l) (hl' : l < q) (hk : 0 ≤ k) (ha : 0 < dot d w)
    (hh : 0 ≤ c * dot d w - s * |area d w|)
    (hr : (2 * l * r) ^ 2 * ‖w‖ ^ 2 ≤ ((3 * q - l) * p) ^ 2 * ‖d‖ ^ 2)
    (hD : let D := (q + l) ^ 2 + (q - l) * (k + l)
          let H := D - 2 * (q - l) * (k - q)
          (H * p) ^ 2 * (‖d‖ ^ 2 * ‖w‖ ^ 2) ≤
            D ^ 2 * (c * dot d w - s * |area d w|) ^ 2) :
    PairTest (d / w) b (r / p) (l / q) (k / q) := by
  have hd : d ≠ 0 := by intro he; simp [he, dot] at ha
  have hw : w ≠ 0 := by intro he; simp [he, dot] at ha
  have hd' := norm_pos_iff.mpr hd
  have hw' := norm_pos_iff.mpr hw
  have hu := div_nonneg hl hq.le
  have hv := div_nonneg hk hq.le
  refine ⟨hb, ?_, hu, (div_lt_one hq).mpr hl', ?_, add_nonneg hv hu, ?_⟩
  · rw [Complex.div_re, ← add_div]
    exact div_nonneg ha.le (Complex.normSq_nonneg _)
  · have hr' : 2 * l * r * ‖w‖ ≤ (3 * q - l) * p * ‖d‖ :=
      le_of_sq_le_sq (by rw [mul_pow, mul_pow _ ‖d‖]; exact hr)
        (mul_nonneg (mul_nonneg (by linarith only [hl', hq]) hp.le) hd'.le)
    rw [norm_div]
    field_simp
    linarith only [hr']
  · let D := (q + l) ^ 2 + (q - l) * (k + l)
    let H := D - 2 * (q - l) * (k - q)
    have hpos : 0 ≤ D := add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hl'.le)
      (add_nonneg hk hl))
    have hm : c * dot d w - s * |area d w| ≤
        p * ((1 - height (d / w) b) * (‖d‖ * ‖w‖)) := by
      rw [relative_height hd hw]
      linarith only [mul_le_mul_of_nonneg_right hc ha.le,
        mul_le_mul_of_nonneg_right hs (abs_nonneg (area d w))]
    have h₁ : H * p * (‖d‖ * ‖w‖) ≤ D * (c * dot d w - s * |area d w|) := by
      apply le_of_sq_le_sq _ (mul_nonneg hpos hh)
      rw [mul_pow, mul_pow ‖d‖, mul_pow D]
      exact hD
    have h₂ : H ≤ D * (1 - height (d / w) b) := by
      apply le_of_mul_le_mul_right _ (mul_pos hp (mul_pos hd' hw'))
      linarith only [h₁.trans (mul_le_mul_of_nonneg_left hm hpos)]
    apply disc hq
    unfold H D at h₂
    linarith only [h₂]

end Erdos1045.Secant.Price
