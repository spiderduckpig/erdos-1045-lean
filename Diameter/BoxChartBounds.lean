module

public import Diameter.Defs
public import Diameter.BoxChartFirst
public import Diameter.BoxChartSmooth

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Chart.Domain

open Real Frozen

variable {n D h r : ℝ}

theorem GDr_le (hd : Domain n D h r) : |GDr D h r| ≤ 0.01 := by
  rw [GDr, abs_mul]
  exact (mul_le_mul hd.Grr_le hd.sin_bound (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem GDD_le (hd : Domain n D h r) : |GDD D h r| ≤ 0.01 := by
  rw [GDD, abs_mul, abs_pow]
  exact (mul_le_mul hd.Grr_le (pow_le_pow_left₀ (abs_nonneg _) hd.sin_bound 2)
    (by positivity) (by norm_num)).trans (by norm_num)

theorem Ghr_le (hd : Domain n D h r) : |Ghr D h r| ≤ 1.01 := by
  rw [Ghr, abs_mul]
  exact (mul_le_mul hd.Grr_le hd.Dcos (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem GDh_le (hd : Domain n D h r) : |GDh D h r| ≤ 0.01 := by
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  rw [abs_mul, abs_mul (F₁ _)]
  have ht := mul_le_mul hd.Ghr_le hd.sin_bound (abs_nonneg _) (by norm_num)
  have hs := mul_le_mul hd.Gr_uniform (abs_cos_le_one h) (abs_nonneg _) (by norm_num)
  unfold Ghr at ht
  unfold Gr at hs
  linarith only [ht, hs, hd.sin_bound]

theorem Ghh_identity (D h r : ℝ) :
    Ghh D h r = D / 2 * (2 - D) +
      (F₂ (E D h r) + 1 / 2) * (D * cos h) ^ 2 + D ^ 2 / 2 * sin h ^ 2 -
      Gr D h r * (D * sin h) - D * (1 - cos h) := by
  unfold Ghh Gr
  linear_combination -(D ^ 2 / 2) * sin_sq_add_cos_sq h

theorem Ghh_estimate (hd : Domain n D h r) :
    |Ghh D h r| ≤ 11 / n ^ 2 + E D h r ^ 2 * 4 + 2 * h ^ 2 +
      54 * small n * (2 * (34.4 * small n)) + h ^ 2 := by
  have ht₀ : |D / 2 * (2 - D)| ≤ 11 / n ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg (by linarith [hd.D_nonneg]) (sub_nonneg.mpr hd.upper))]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr hd.upper) (by linarith [hd.upper])).trans hd.lower
  have ht₁ : |(F₂ (E D h r) + 1 / 2) * (D * cos h) ^ 2| ≤ E D h r ^ 2 * 4 := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul hd.F₂_error (by
      linarith only [pow_le_pow_left₀ (abs_nonneg _) hd.Dcos 2]) (sq_nonneg _) (sq_nonneg _)
  have ht₂ : |D ^ 2 / 2 * sin h ^ 2| ≤ 2 * h ^ 2 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ D ^ 2 / 2 * sin h ^ 2)]
    refine mul_le_mul ?_ ?_ (sq_nonneg _) (by norm_num)
    · nlinarith [hd.D_nonneg, hd.upper]
    · simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (sin h)) abs_sin_le_abs 2
  have ht₃ : |Gr D h r * (D * sin h)| ≤ 54 * small n * (2 * (34.4 * small n)) := by
    rw [abs_mul]
    refine mul_le_mul hd.Gr_small ?_ (abs_nonneg _) (mul_nonneg (by norm_num)
      (small_pos hd.hn).le)
    exact hd.Dsin.trans (mul_le_mul_of_nonneg_left hd.sin_small (by norm_num))
  have ht₄ : |D * (1 - cos h)| ≤ h ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg hd.D_nonneg hd.cos_error.1)]
    linarith only [mul_le_mul_of_nonneg_left hd.cos_error.2 hd.D_nonneg,
      mul_le_mul_of_nonneg_right hd.upper (sq_nonneg h)]
  rw [Ghh_identity]
  refine (abs_sub _ _).trans (add_le_add ?_ ht₄)
  refine (abs_sub _ _).trans (add_le_add ?_ ht₃)
  refine (abs_add_le _ _).trans (add_le_add ?_ ht₂)
  exact (abs_add_le _ _).trans (add_le_add ht₀ ht₁)

theorem Ghh_le (hd : Domain n D h r) : |Ghh D h r| ≤ 20 / n ^ 2 := by
  have ht := hd.Ghh_estimate
  rw [div_eq_mul_one_div (11 : ℝ)] at ht
  rw [div_eq_mul_one_div (20 : ℝ)]
  linarith only [ht, hd.E_sq, hd.h_sq, small_sq hd.hn, show 0 ≤ 1 / n ^ 2 by positivity]

end Erdos1045.Box.Chart.Domain
