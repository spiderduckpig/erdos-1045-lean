module

public import Diameter.GraphInterval
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A short analytic estimate of the residual cut power

Write t for the excess of one half over the proportion of positive signs.
The first harmonic leaves a quadratic upper bound in t². In the middle of
the interval the second harmonic accounts for the extra saving.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Radial

open Real Spectral

theorem pi_window : 9.85 ≤ π^2 ∧ π^2 ≤ 9.87 := by
  constructor
  · nlinarith [pi_gt_d2]
  · nlinarith [(sq_le_sq₀ pi_pos.le (by norm_num)).mpr pi_lt_d4.le]

theorem tail_quadratic {t B : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 0.4)
    (hb : B ≤ 1 - 4 * t^2 - 8 * cos (π * t)^2 / π^2) :
    B ≤ 0.1895 + 4*t^2 - 19.7*(t^2)^2 := by
  have hp := pi_window
  have hu : 0 ≤ 1 - (π * t)^2/2 := by
    rw [mul_pow]
    linarith only [mul_le_mul hp.2 ((sq_le_sq₀ ht (by norm_num)).mpr ht') (sq_nonneg _) (by norm_num)]
  have hq := (sq_le_sq₀ hu (hu.trans one_sub_sq_div_two_le_cos)).mpr
    (one_sub_sq_div_two_le_cos (x := π*t))
  have hh : 8 / π^2 ≤ 8 * cos (π * t)^2 / π^2 + 8*t^2 - 2*π^2*(t^2)^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < π^2 by positivity)
    rw [sub_mul,add_mul,div_mul_cancel₀ _ (by positivity),div_mul_cancel₀ _ (by positivity)]
    linarith only [hq]
  have hpi : 0.8105 ≤ 8 / π^2 := (le_div_iff₀ (by positivity)).mpr (by linarith [hp.2])
  linarith only [hb,hh,hpi,mul_le_mul_of_nonneg_right hp.1 (sq_nonneg (t^2))]

theorem second_window {t : ℝ} (ha : 0.2 ≤ t) (hb : t ≤ 0.39) :
    0.072 ≤ 2 * sin (2*π*t)^2 / π^2 := by
  have hv : |1/2-2*t| ≤ 0.28 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hw : (1/2-2*t)^2 ≤ 0.28^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr hv
  have hsin : 0.6 ≤ sin (2*π*t) := by
    rw [← Real.cos_pi_div_two_sub,show π/2-2*π*t = π * (1/2-2*t) by ring]
    refine le_trans ?_ one_sub_sq_div_two_le_cos
    rw [mul_pow]
    linarith only [mul_le_mul pi_window.2 hw (sq_nonneg _) (by norm_num)]
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [hsin,pi_window.2]

theorem coarse_constants {t B C : ℝ} (ht : 0 ≤ t)
    (hb : B ≤ 1 - 4 * t^2 - 8 * cos (π * t)^2 / π^2)
    (hc : 2 * sin (2*π*t)^2 / π^2 ≤ C) :
    0.672 * B ≤ 0.27 ∧ B - 0.5*C ≤ 0.36 := by
  have hc' : 0 ≤ C := le_trans (by positivity) hc
  by_cases h : t ≤ 0.4
  · have hu := tail_quadratic ht h hb
    have hv : B ≤ 0.394 := by linarith only [hu,sq_nonneg (t^2-20/197)]
    refine ⟨by linarith only [hv],?_⟩
    by_cases ha : t < 0.2
    · have ha' : t^2 ≤ 0.2^2 := (sq_le_sq₀ ht (by norm_num)).mpr ha.le
      linarith only [hu,ha',sq_nonneg (t^2),hc']
    by_cases hb' : t ≤ 0.39
    · linarith only [hv,hc,second_window (le_of_not_gt ha) hb']
    have ht' : 0.39^2 ≤ t^2 := (sq_le_sq₀ (by norm_num) ht).mpr (lt_of_not_ge hb').le
    linarith only [hu,ht',sq_nonneg (t^2-0.39^2),hc']
  have ht' : 0.4^2 ≤ t^2 := (sq_le_sq₀ (by norm_num) ht).mpr (lt_of_not_ge h).le
  have he : 0 ≤ 8 * cos (π*t)^2 / π^2 := by positivity
  constructor <;> linarith only [ht',he,hb,hc']

end Erdos1045.Radial
