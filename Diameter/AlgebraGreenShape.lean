module

public import Diameter.AlgebraGreenEndpoints
public import Diameter.PerimeterGreen
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Diameter.BuildGroup0297

/-!
# Monotonicity of the continuous Green function

On the far arc substitute the elementary bounds log x ≥ 1−1/x
and π/2−t ≥ cos t in the first derivative. The remaining inequality
uses only sin² t ≥ 1/2.
-/

@[expose] public section

namespace Erdos1045.Box.Green

open Real

variable {t : ℝ}

theorem far_cos_le_sin (hl : π / 4 ≤ t) (hu : t ≤ π / 2) : cos t ≤ sin t := by
  rw [← sin_pi_div_two_sub]
  exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hu (by linarith)

theorem K'_far_nonneg (hl : π / 4 ≤ t) (hu : t ≤ π / 2) : 0 ≤ K' t := by
  have ht : 0 < t := by linarith [pi_pos]
  have hs := green_sin_pos ht hu
  have hc := green_cos_nonneg ht hu
  have hsq := sq_le_sq₀ hc hs.le |>.mpr (far_cos_le_sin hl hu)
  have he := sin_sq_add_cos_sq t
  have hs2 : 1/2 ≤ sin t ^ 2 := by linarith
  have hc2 : cos t ^ 2 ≤ 1/2 := by linarith
  have hlog : sin t - 1/2 ≤ sin t * log (2 * sin t) := by
    have hi := mul_le_mul_of_nonneg_left
      (one_sub_inv_le_log_of_pos (show 0 < 2 * sin t by positivity)) hs.le
    have h : sin t * (1 - (2 * sin t)⁻¹) = sin t - 1/2 := by
      field_simp
    exact h.symm.trans_le hi
  have hc' : cos t ≤ π/2 - t := by
    rw [← sin_pi_div_two_sub]
    exact sin_le (by linarith)
  have hd : cos t ^ 2 / sin t ≤ sin t - 1/2 + cos t ^ 2 := by
    rw [div_le_iff₀ hs]
    nlinarith [mul_nonneg (sub_nonneg.mpr hc2) (sub_nonneg.mpr (sin_le_one t))]
  unfold K'
  nlinarith [mul_le_mul_of_nonneg_right hc' hc]

theorem K'_near_nonpos (ht : 0 < t) (hu : t ≤ π / 12) : K' t ≤ 0 := by
  have hu' : t ≤ π / 2 := by linarith [pi_pos]
  have hs := green_sin_pos ht hu'
  have hsu : sin t ≤ 0.3 := by linarith [sin_le ht.le, pi_lt_d2]
  have hlog := mul_nonpos_of_nonneg_of_nonpos hs.le
    (log_nonpos (show 0 ≤ 2 * sin t by positivity) (by linarith))
  have hd : 2 ≤ cos t ^ 2 / sin t := by
    rw [le_div_iff₀ hs]
    nlinarith [sin_sq_add_cos_sq t]
  have hm : (π/2 - t)*cos t ≤ 2 := by
    have h := mul_le_mul_of_nonneg_left (cos_le_one t) (sub_nonneg.mpr hu')
    linarith [pi_lt_four]
  unfold K'
  linarith

theorem K_far_monotone : MonotoneOn K (Set.Icc (π/4) (π/2)) := by
  have hd (x : ℝ) (hx : x ∈ Set.Icc (π/4) (π/2)) :=
    hasDerivAt_K (show 0 < x by linarith [hx.1, pi_pos]) hx.2
  exact monotoneOn_of_hasDerivWithinAt_nonneg (f' := K') (convex_Icc _ _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun _ hx => K'_far_nonneg (interior_subset hx).1 (interior_subset hx).2)

theorem K_near_antitone : AntitoneOn K (Set.Ioc 0 (π/12)) := by
  have hd (x : ℝ) (hx : x ∈ Set.Ioc 0 (π/12)) :=
    hasDerivAt_K hx.1 (by linarith [hx.2, pi_pos])
  exact antitoneOn_of_hasDerivWithinAt_nonpos (f' := K') (convex_Ioc _ _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun _ hx => K'_near_nonpos (interior_subset hx).1 (interior_subset hx).2)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem K'_pi_div_four : 0.046 < K' (π / 4) := by
  have hx : (⟨78539816/10^8, 78539817/10^8⟩ : QI).Holds (π / 4) := by
    norm_num [QI.Holds]
    constructor <;> linarith [pi_gt_d20, pi_lt_d20]
  have hs := hx.sin 14
  have hc := hx.cos 14
  have hl := ((QI.holds_point 2).mul hs).log_of_check
    (b := ⟨346571/10^6, 346576/10^6⟩) 14 (by decide +kernel)
  have hh := ((((hs.mul hl).sub (hc.sq.div hs (by decide +kernel))).add
    ((Endpoint.halfPi_holds.sub hx).mul hc))).div (QI.holds_point 2) (by decide +kernel)
  have h := (QI.holds_point (46/1000)).lt_of_hi_lt_lo hh (by decide +kernel)
  unfold K'
  norm_num at h ⊢
  exact h

end Erdos1045.Box.Green
