module

public import Diameter.Defs
public import Diameter.BoxChartRange
import Diameter.BuildAfterConeDualScalar

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Chart.Domain

open Real Frozen

variable {n D h r : ℝ}

theorem Gr_small (hd : Domain n D h r) : |Gr D h r| ≤ 54 * small n := by
  rw [Gr, F₁, abs_div, abs_neg, abs_of_pos hd.F_pos, div_le_iff₀ hd.F_pos]
  have hs := small_pos hd.hn
  linarith only [hd.E_small, mul_le_mul_of_nonneg_left hd.F_lower hs.le, hs]

theorem Gr_le (hd : Domain n D h r) : |Gr D h r| ≤ 54 * kappa n / n ^ 2 := by
  rw [mul_div_assoc]
  exact hd.Gr_small

theorem Gr_uniform (hd : Domain n D h r) : |Gr D h r| ≤ 0.0033 := by
  linarith only [hd.Gr_small, small_bound hd.hn]

theorem GD_le (hd : Domain n D h r) : |GD D h r| ≤ 1.00002 := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have ht := mul_le_mul hd.Gr_uniform hd.sin_bound (abs_nonneg _) (by norm_num)
  unfold Gr at ht
  linarith only [ht, abs_cos_le_one h]

theorem Gh_identity (hd : Domain n D h r) :
    Gh D h r * F (E D h r) = D * (G D h r * sin h - r * cos h) := by
  have hp := hd.F_pos
  unfold Gh F₁ G
  rw [add_mul, mul_right_comm (-E D h r / F (E D h r)), div_mul_cancel₀ _ hp.ne']
  unfold E
  ring

theorem Gh_le (hd : Domain n D h r) : |Gh D h r| ≤ 38 / n ^ 2 := by
  have hp := hd.npos
  have hs : |G D h r * sin h| ≤ 11.3 / n ^ 2 * 0.0021 := by
    rw [abs_mul]
    exact mul_le_mul hd.G_le hd.sin_bound (abs_nonneg _) (by positivity)
  have hr : |r * cos h| ≤ 36.61 / n ^ 2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans hd.radius
  have ht : |G D h r * sin h - r * cos h| ≤ 11.3 / n ^ 2 * 0.0021 + 36.61 / n ^ 2 :=
    (abs_sub _ _).trans (add_le_add hs hr)
  apply le_of_mul_le_mul_right _ hd.F_pos
  rw [← abs_of_pos hd.F_pos, ← abs_mul, abs_of_pos hd.F_pos, hd.Gh_identity, abs_mul]
  refine (mul_le_mul hd.D_abs ht (abs_nonneg _) (by norm_num)).trans ?_
  field_simp
  linarith only [hd.F_lower]

theorem Grr_le (hd : Domain n D h r) : |Grr D h r| ≤ 0.501 := by
  rw [Grr, F₂, abs_div, abs_neg, abs_of_pos (show (0 : ℝ) < 4 by norm_num),
    abs_of_pos (pow_pos hd.F_pos 3), div_le_iff₀ (pow_pos hd.F_pos 3)]
  linarith only [pow_le_pow_left₀ (by norm_num) hd.F_lower 3]

theorem F₂_error (hd : Domain n D h r) :
    |F₂ (E D h r) + 1 / 2| ≤ E D h r ^ 2 := by
  let x := E D h r
  have he₁ : F x ^ 3 ≤ 8 := by
    linarith only [pow_le_pow_left₀ hd.F_pos.le hd.F_upper 3]
  have he₂ : 2 ≤ F x ^ 3 := by
    linarith only [pow_le_pow_left₀ (by norm_num) hd.F_lower 3]
  have he₃ : 8 - F x ^ 3 ≤ 4 * x ^ 2 := by
    have hf : F x ^ 3 = F x * (4 - x ^ 2) := by rw [← hd.F_sq]; ring
    rw [hf]
    linarith only [hd.F_deficit, mul_le_mul_of_nonneg_right hd.F_upper (sq_nonneg x)]
  have hf : 0 < F x ^ 3 := pow_pos hd.F_pos _
  change |(-4 / F x ^ 3) + 1 / 2| ≤ x ^ 2
  apply abs_le.mpr
  constructor
  · rw [← sub_le_iff_le_add, le_div_iff₀ hf]
    linarith only [he₃, mul_le_mul_of_nonneg_left he₂ (sq_nonneg x)]
  · rw [← le_sub_iff_add_le, div_le_iff₀ hf]
    linarith only [he₁, mul_nonneg (sq_nonneg x) hf.le]

end Erdos1045.Box.Chart.Domain
