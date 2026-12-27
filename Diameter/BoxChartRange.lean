module

public import Diameter.Defs
public import Diameter.BoxChart
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Chart

open Real Frozen

def small (n : ℝ) := kappa n / n ^ 2

theorem small_pos {n : ℝ} (hn : 128 ≤ n) : 0 < small n := by
  have hp : 0 < n := by linarith
  unfold small kappa
  positivity

theorem small_sq {n : ℝ} (hn : 128 ≤ n) : small n ^ 2 ≤ 1 / n ^ 2 / 16384 := by
  have hp : 0 < n := by linarith
  rw [small, div_pow, kappa, sq_sqrt (by positivity)]
  field_simp
  linarith

theorem small_bound {n : ℝ} (hn : 128 ≤ n) : small n ≤ 1 / 16384 := by
  have h : 1 / n ^ 2 ≤ 1 / 16384 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  nlinarith [small_sq hn]

theorem small_lower {n : ℝ} (hn : 128 ≤ n) : 1 / n ^ 2 ≤ small n := by
  have hk : 1 ≤ kappa n := (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  exact div_le_div_of_nonneg_right hk (sq_nonneg _)

namespace Domain

variable {n D h r : ℝ}

theorem npos (hd : Domain n D h r) : 0 < n := by linarith [hd.hn]

theorem D_nonneg (hd : Domain n D h r) : 0 ≤ D := by
  have ht : 11 / n ^ 2 ≤ 2 := (div_le_iff₀ (pow_pos hd.npos 2)).mpr (by nlinarith [hd.hn])
  linarith [hd.lower]

theorem D_abs (hd : Domain n D h r) : |D| ≤ 2 :=
  (abs_of_nonneg hd.D_nonneg).trans_le hd.upper

theorem h_small (hd : Domain n D h r) : |h| ≤ 34.4 * small n := by
  rw [small, ← mul_div_assoc]
  exact hd.angle

theorem sin_small (hd : Domain n D h r) : |sin h| ≤ 34.4 * small n :=
  abs_sin_le_abs.trans hd.h_small

theorem sin_bound (hd : Domain n D h r) : |sin h| ≤ 0.0021 := by
  linarith only [hd.sin_small, small_bound hd.hn]

theorem cos_error (_hd : Domain n D h r) : 0 ≤ 1 - cos h ∧ 1 - cos h ≤ h ^ 2 / 2 :=
  ⟨sub_nonneg.mpr (cos_le_one _), by linarith [one_sub_sq_div_two_le_cos (x := h)]⟩

theorem Dcos (hd : Domain n D h r) : |D * cos h| ≤ 2 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans hd.D_abs

theorem Dsin (hd : Domain n D h r) : |D * sin h| ≤ 2 * |sin h| := by
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right hd.D_abs (abs_nonneg _)

theorem h_sq (hd : Domain n D h r) : h ^ 2 ≤ 34.4 ^ 2 * small n ^ 2 := by
  simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg h) hd.h_small 2

theorem E_small (hd : Domain n D h r) : |E D h r| ≤ 106 * small n := by
  refine (abs_add_le (D * sin h) r).trans ?_
  have hr := hd.radius
  rw [div_eq_mul_one_div (36.61 : ℝ)] at hr
  linarith only [hd.Dsin, hd.sin_small, hr, small_lower hd.hn, small_pos hd.hn]

theorem E_bound (hd : Domain n D h r) : |E D h r| ≤ 0.0065 := by
  linarith only [hd.E_small, small_bound hd.hn]

theorem E_sq (hd : Domain n D h r) : E D h r ^ 2 ≤ 106 ^ 2 * small n ^ 2 := by
  simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hd.E_small 2

theorem radicand (hd : Domain n D h r) : 0 < 4 - E D h r ^ 2 := by
  nlinarith only [pow_le_pow_left₀ (abs_nonneg _) hd.E_bound 2, sq_abs (E D h r)]

theorem F_sq (hd : Domain n D h r) : F (E D h r) ^ 2 = 4 - E D h r ^ 2 :=
  sq_sqrt hd.radicand.le

theorem F_lower (hd : Domain n D h r) : 1.99998 ≤ F (E D h r) := by
  apply (le_sqrt (by norm_num) hd.radicand.le).mpr
  nlinarith only [pow_le_pow_left₀ (abs_nonneg _) hd.E_bound 2, sq_abs (E D h r)]

theorem F_pos (hd : Domain n D h r) : 0 < F (E D h r) := by linarith [hd.F_lower]

theorem F_upper (hd : Domain n D h r) : F (E D h r) ≤ 2 := by
  nlinarith only [hd.F_sq, sq_nonneg (E D h r)]

theorem F_deficit (hd : Domain n D h r) : 2 - F (E D h r) ≤ E D h r ^ 2 / 2 := by
  nlinarith only [hd.F_sq, mul_nonneg hd.F_pos.le (sub_nonneg.mpr hd.F_upper)]

theorem G_le (hd : Domain n D h r) : |G D h r| ≤ 11.3 / n ^ 2 := by
  have hh := mul_le_mul_of_nonneg_left hd.cos_error.2 hd.D_nonneg
  have hp := mul_le_mul_of_nonneg_right hd.upper (sq_nonneg h)
  have hl := mul_nonneg hd.D_nonneg hd.cos_error.1
  have hs := hd.lower
  rw [div_eq_mul_one_div (11 : ℝ)] at hs
  rw [div_eq_mul_one_div (11.3 : ℝ)]
  unfold G
  apply abs_le.mpr
  constructor
  · linarith only [hd.F_deficit, hd.E_sq, small_sq hd.hn, hd.upper, hl,
      show 0 ≤ 1 / n ^ 2 by positivity]
  · linarith only [hd.F_upper, hs, hh, hp, hd.h_sq, small_sq hd.hn,
      show 0 ≤ 1 / n ^ 2 by positivity]

theorem G_eps {n : ℕ} (hd : Domain n D h r) : |G D h r| < eps n * 1.8 := by
  have hn : 128 ≤ n := by exact_mod_cast hd.hn
  apply hd.G_le.trans_lt
  rw [div_lt_iff₀ (pow_pos hd.npos 2)]
  linarith only [(eps_bounds hn).1]

end Domain
end Erdos1045.Box.Chart
